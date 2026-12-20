// Subspace Emissary nuzlocke randomizer for Super Smash Bros. Brawl (RSBE01 rev 1).
//
// Rules (iTaKu's nuzlocke):
//   * Every story character is replaced by another one, the same one for the whole run
//     (a random permutation of the 36 fighters, drawn when the run starts: a fighter may draw itself).
//   * The number of characters a level gives you and the story itself are unchanged.
//   * One recruit per level ("zone"): when a level brings in characters you have never had,
//     one of them, drawn at random, is recruited; the others are missed for the whole run.
//   * A character that loses its life is dead for the rest of the run.
//   * A dead or missed character's place stays empty: one life less for that level.
//   * Each time the Subspace Emissary starts, a question on screen: play the nuzlocke or a normal
//     game (the mod then changes nothing until the Subspace Emissary is left).
//   * No living character for a level: the run is lost (the mod stops changing the game).
//   * Every new Subspace Emissary game is a new run with a new draw: a team written for the
//     story's first step (level id 0x01......) once the run has gone past it, or is lost.
//   * The opening: the run's first recruit is Kirby's stand-in. Until then Mario's stand-in only
//     plays as a guest (the story's first fights); once Kirby is met, Mario is missed.
//
// How: no hook in the game's code. Once per frame (VI retrace) this reads the Subspace
// Emissary team the game wrote into its adventure save data and rewrites it before the level
// loads. Layout of gmAdvData (g_GameGlobal->m_advData), from sqAdventure::setSelChar
// (sora_scene, 0x806EC000) and Project+Ex's Subspace codes:
//   +0x2B4 u8      number of selected fighters
//   +0x2B5 u8      index of the next one to come in
//   +0x2B9 u8[37]  their gmCharacterKind, 0xFF when unused
//   +0x2DE/+0x2DF  the form players 1 and 2 last chose (Sheik, Zero Suit Samus...): left alone
//   +0x2E0         99 stock entries of 8 bytes: s32 state (0 used, -1 free), u8 kind
//   +0x5FA s8      number of stock entries in use (the lives left)
//   +0x5FB s8      the number of fighters in the team (setSelChar counts every one): when the
//                  level starts, sora_adv_stage (fn_40_1048C) rebuilds the stock entries from it,
//                  0x5FB - 1 fighters after the one in play, plus one generic life per entry of state 1
//   +0x620 u32     current level id: 0xLLAA0100, LL the step of the story, AA the area; LLAA is a
//                  level of the map (0300 then 0301 for the next one): the "zone"
// A level's team is a fresh write of these lists (from the selection screen or the story).
// The game clears the whole list of selected fighters when it writes one, so this mod leaves a
// mark in the list's last slot (never used: no team has 37 fighters) to recognise its own team.
// The fighter in play is not in the stock entries: they hold the ones still to come, so a team
// of n fighters is written with n-1 entries (one life per fighter). When a life is lost the game
// drops the first entry and that fighter comes in: the one that was in play is dead. The game
// over scene (scAdvGameover) is the last fighter's death.
//
// Fighters a level imposes (Pit, Kirby against Petey Piranha...) are not taken from those lists: the
// game sets them straight into the match setup when the level starts (sqAdventure, 0x806EB2C8..E8),
// in the same frame. A Gecko hook there (CheatLines below, at 0x806EB2EC) swaps the fighter it set for
// its stand-in through a table of 64 bytes after the word "NUZL" in the hook; this mod keeps that
// table filled from the run (0xFF: leave the fighter; a missed or dead fighter gets one of the living
// team instead, as it has no place of its own). The hook does it for imposed fighters, and for
// a team the game has just written (no mark yet); a team this mod wrote is already its own.
//
// State: UserData\Nuzlocke\state.txt (a new game, or deleting it, starts a new run). Log: UserData\Nuzlocke\log.txt.

#include "sse_nuzlocke.h"

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <ctime>
#include <filesystem>
#include <fstream>
#include <atomic>
#include <map>
#include <mutex>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <vector>

#include <aurora/imgui.h>

#include "det_clock.h"
#include "guest_code_patch.h"
#include "netplay/menu_kit.h"
#include "memory.h"
#include "runtime_config.h"
#include "runtime_log.h"

namespace fs = std::filesystem;

namespace SseNuzlocke {
namespace {

constexpr uint32_t kGameGlobal = 0x805A00E0u;   // GameGlobal* g_GameGlobal
constexpr uint32_t kSequenceRoot = 0x805B50ACu; // gfSceneManager* (as Project+ reads it)

constexpr uint32_t kSelCount = 0x2B4, kSelIndex = 0x2B5, kSelIds = 0x2B9;
constexpr uint32_t kStocks = 0x2E0, kStockCount = 0x5FA, kStockCount2 = 0x5FB, kLevelId = 0x620;
constexpr int kMaxSel = 37, kMaxStocks = 99;  // +0x2DE/+0x2DF after the list: players 1 and 2's forms, kept
constexpr uint8_t kMark = 0xFE;  // in the list's last slot (+0x2DD): this mod wrote the team

// The 36 fighters the permutation draws from (gmCharacterKind). Sheik, the Ice Climbers' halves
// and the Pokemon Trainer's three Pokemon are folded into one entry each (see Canonical).
constexpr std::array<uint8_t, 36> kPool = {
    0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0A, 0x0B,
    0x0C, 0x0D, 0x0E, 0x10, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18, 0x19, 0x1A,
    0x1B, 0x1C, 0x1F, 0x23, 0x24, 0x25, 0x26, 0x27, 0x28, 0x29, 0x2A, 0x2B};

constexpr const char* kNames[0x2C] = {
    "Mario", "Donkey Kong", "Link", "Samus", "Zero Suit Samus", "Yoshi", "Kirby", "Fox",
    "Pikachu", "Luigi", "Captain Falcon", "Ness", "Bowser", "Peach", "Zelda", "Sheik",
    "Ice Climbers", "Popo", "Nana", "Marth", "Mr. Game & Watch", "Falco", "Ganondorf", "Wario",
    "Meta Knight", "Pit", "Olimar", "Lucas", "Diddy Kong", "Charizard (Trainer)", "Charizard",
    "Pokemon Trainer", "Squirtle", "Ivysaur (Trainer)", "Ivysaur", "King Dedede", "Lucario",
    "Ike", "R.O.B.", "Jigglypuff", "Toon Link", "Wolf", "Snake", "Sonic"};

enum Status : uint8_t { Unknown = 0, Recruited = 1, Missed = 2, Dead = 3 };
constexpr const char* kStatusNames[] = {"inconnu", "recrute", "rate", "mort"};

// One fighter per pool entry: Sheik is Zelda, Popo and Nana are the Ice Climbers, the
// Trainer's Pokemon are the Trainer. 0xFF for anything that is not in the pool.
uint8_t Canonical(uint8_t kind) {
    switch (kind) {
    case 0x0F: return 0x0E;
    case 0x11: case 0x12: return 0x10;
    case 0x1D: case 0x1E: case 0x1F: case 0x20: case 0x21: case 0x22: return 0x1F;
    default: break;
    }
    return std::find(kPool.begin(), kPool.end(), kind) != kPool.end() ? kind : 0xFF;
}

const char* Name(uint8_t kind) { return kind < 0x2C ? kNames[kind] : "?"; }

struct Run {
    bool loaded = false;
    uint64_t seed = 0;
    bool lost = false;
    std::array<uint8_t, 0x40> map{};      // canonical story fighter -> the fighter you get
    std::array<uint8_t, 0x40> status{};   // per canonical story fighter
    std::set<uint32_t> zones;             // levels whose recruit has been drawn
    std::mt19937_64 rng;
};

struct Team {
    bool marked = false;  // written by this mod
    uint8_t selCount = 0;
    std::array<uint8_t, kMaxSel> sel{};
    int8_t stockCount = 0;
    std::array<uint8_t, kMaxStocks> stock{};
    uint32_t level = 0;  // not compared: the level id alone moving is no change of team
    bool operator==(const Team& o) const {
        if (marked != o.marked || selCount != o.selCount || stockCount != o.stockCount) return false;
        for (int i = 0; i < selCount && i < kMaxSel; ++i) if (sel[i] != o.sel[i]) return false;
        for (int i = 0; i < stockCount && i < kMaxStocks; ++i) if (stock[i] != o.stock[i]) return false;
        return true;
    }
};

constexpr const char* kCheat[] = {
    "*Nuzlocke de l'Univers subspatial : remplace les personnages que l'histoire impose.",
    "C26EB2EC 00000014",
    "816F0014 2C0B0000",
    "41810024 7FCB0775",
    "4080001C 3D80805A",
    "818C00E0 818C0030",
    "896C02DD 280B00FE",
    "41820070 48000049",
    "4E555A4C FFFFFFFF",
    "FFFFFFFF FFFFFFFF",
    "FFFFFFFF FFFFFFFF",
    "FFFFFFFF FFFFFFFF",
    "FFFFFFFF FFFFFFFF",
    "FFFFFFFF FFFFFFFF",
    "FFFFFFFF FFFFFFFF",
    "FFFFFFFF FFFFFFFF",
    "FFFFFFFF 7D8802A6",
    "89710000 280B0040",
    "40800018 7D8C5A14",
    "896C0004 280B00FF",
    "41820008 99710000",
    "38000000 00000000",
    // Level start (sora_scene fn_1_3113C): the game adds the level's generic lives (two loops on
    // counts from the level table, one by difficulty). Not to a team of this mod (marked): the
    // counts read as 0.
    "C26ECC74 00000005",
    "3D80805A 818C00E0",
    "818C0030 898C02DD",
    "280C00FE 40820008",
    "38000000 7C0903A6",
    "60000000 00000000",
    "C26ECD3C 00000005",
    "3D80805A 818C00E0",
    "818C0030 898C02DD",
    "280C00FE 40820008",
    "38000000 7C0903A6",
    "60000000 00000000",
    "C26ECDE8 00000005",
    "3D80805A 818C00E0",
    "818C0030 898C02DD",
    "280C00FE 40820008",
    "39000000 7D0903A6",
    "2C080000 00000000",
    // Character select (sora_menu_sel_char, setCharPic): note the fighter the cursor is on (r4, a
    // MuSelchkind) in a mailbox after "NZSC", for the mod to show its stand-in.
    "C269742C 00000006",
    "7C0802A6 48000015",
    "4E5A5343 FFFFFFFF",
    "FFFFFFFF FFFFFFFF",
    "7D8802A6 7C0803A6",
    "906C0004 908C0008",
    "9421FF80 00000000",
    nullptr};
constexpr uint32_t kCodeListSlot = 0x80001804u;  // the code handler's code list address
constexpr uint32_t kTableMagic = 0x4E555A4Cu;     // "NUZL", after the hook's bl
uint32_t g_table = 0;                             // the table's guest address (0: not found)
constexpr uint32_t kHoverMagic = 0x4E5A5343u;     // "NZSC", the character select mailbox
constexpr uint32_t kSelchkindTable = 0x80455458u; // muMenu's MuSelchkind table: 16 bytes each, byte 0 the fighter
uint32_t g_hover = 0;                             // the mailbox's guest address (0: not found)
uint32_t g_hoverLast = 0xFFFFFFFFu;
std::string g_hoverText;                          // shown on the character select (g_screenMutex)
uint8_t g_visualShown = 0xFF;                     // the fighter g_hoverText is about (adventure choice)
std::array<uint8_t, 0x40> g_tableShadow{};
bool g_tableWritten = false;

Run g_run;
bool g_haveLast = false;
Team g_last;          // the team as it was after this mod last looked at (or wrote) it
uint8_t g_active = 0xFF;  // the fighter of ours in play (0xFF: none known)
std::map<uint32_t, std::vector<uint8_t>> g_offered;  // per level: every story fighter it offered
std::vector<uint8_t> g_ours;  // the team this mod last wrote
int g_reserve = 0;            // lives it should have left after the one in play
uint32_t g_frame = 0;
bool g_enabled = false;
bool g_inAdventure = false;

// The question asked when the Subspace Emissary starts.
enum Choice : int { Ask = 0, Nuzlocke = 1, Normal = 2 };
std::atomic<int> g_choice{Ask};
int g_promptFocus = 0;  // 0: nuzlocke, 1: normal game

// The "run lost" screen: full screen for a while when the run is lost, then a small banner.
constexpr int kLostScreenFrames = 60 * 20;
std::mutex g_screenMutex;
int g_lostScreenFrames = 0;
std::string g_lostReason, g_lostDead, g_lostMissed;
size_t g_lostZones = 0;
void ShowLostScreen(bool fullScreen, const std::string& reason);

fs::path Folder() { return RuntimeConfigFile::ApplicationDataDirectory() / "Nuzlocke"; }

void Log(const std::string& line) {
    RT_LOG(RT_TAG_MOD) << "nuzlocke: " << line << std::endl;
    std::ofstream out(Folder() / "log.txt", std::ios::app);
    if (!out) return;
    const std::time_t now = std::time(nullptr);
    char stamp[32];
    std::strftime(stamp, sizeof stamp, "%H:%M:%S", std::localtime(&now));
    out << stamp << "  " << line << "\n";
}

std::string Hex(uint32_t value, int digits = 2) {
    char buffer[16];
    std::snprintf(buffer, sizeof buffer, "%0*X", digits, value);
    return buffer;
}

std::string Describe(const std::vector<uint8_t>& kinds) {
    std::string text;
    for (uint8_t k : kinds) text += (text.empty() ? "" : ", ") + std::string(Name(k));
    return text.empty() ? "(personne)" : text;
}

void Save() {
    std::ofstream out(Folder() / "state.txt", std::ios::trunc);
    if (!out) return;
    out << "# Nuzlocke de l'Univers subspatial. Supprime ce fichier pour commencer un nouveau run.\n";
    out << "seed " << g_run.seed << "\n";
    out << "lost " << (g_run.lost ? 1 : 0) << "\n";
    for (uint8_t k : kPool)
        out << "fighter " << Hex(k) << " " << Hex(g_run.map[k]) << " " << int(g_run.status[k])
            << "   # " << Name(k) << " -> " << Name(g_run.map[k]) << " (" << kStatusNames[g_run.status[k]] << ")\n";
    out << "zones";
    for (uint32_t z : g_run.zones) out << " " << Hex(z, 4);
    out << "\n";
}

void NewRun() {
    g_run = Run{};
    g_offered.clear();
    g_run.seed = static_cast<uint64_t>(std::chrono::system_clock::now().time_since_epoch().count());
    g_run.rng.seed(g_run.seed);
    std::array<uint8_t, kPool.size()> shuffled = kPool;
    std::shuffle(shuffled.begin(), shuffled.end(), g_run.rng);
    for (size_t i = 0; i < kPool.size(); ++i) g_run.map[kPool[i]] = shuffled[i];
    g_run.loaded = true;
    Save();
    Log("nouveau run, graine " + std::to_string(g_run.seed));
}

void Load() {
    std::ifstream in(Folder() / "state.txt");
    if (!in) { NewRun(); return; }
    Run run;
    bool haveMap = false;
    std::string line;
    while (std::getline(in, line)) {
        std::istringstream words(line);
        std::string key;
        words >> key;
        if (key == "seed") words >> run.seed;
        else if (key == "lost") { int v = 0; words >> v; run.lost = v != 0; }
        else if (key == "fighter") {
            std::string from, to;
            int status = 0;
            words >> from >> to >> status;
            const uint8_t f = uint8_t(std::stoul(from, nullptr, 16)), t = uint8_t(std::stoul(to, nullptr, 16));
            if (Canonical(f) == f && Canonical(t) == t && f < 0x40) {
                run.map[f] = t;
                run.status[f] = uint8_t(std::clamp(status, 0, 3));
                haveMap = true;
            }
        } else if (key == "zones") {
            std::string z;
            while (words >> z) run.zones.insert(uint32_t(std::stoul(z, nullptr, 16)));
        }
    }
    if (!haveMap) { NewRun(); return; }
    // Draws after a restart only need to be random, not reproducible.
    run.rng.seed(run.seed ^ static_cast<uint64_t>(std::chrono::steady_clock::now().time_since_epoch().count()));
    run.loaded = true;
    g_run = std::move(run);
    Log("run repris, graine " + std::to_string(g_run.seed) + (g_run.lost ? " (RUN PERDU)" : ""));
    if (g_run.lost) ShowLostScreen(false, "Plus aucun personnage vivant pour affronter ce niveau.");
}

bool Read8(uint32_t a, uint8_t& v) {
    try { v = Memory::Read8(a); return true; } catch (const Memory::AccessViolation&) { return false; }
}
bool Write8(uint32_t a, uint8_t v) {
    try { Memory::Write8(a, v); return true; } catch (const Memory::AccessViolation&) { return false; }
}
bool PlausiblePointer(uint32_t p) {
    return (p >= 0x80000000u && p < 0x81800000u) || (p >= 0x90000000u && p < 0x94000000u);
}

// A name the game keeps as a C string (up to 31 characters), "" if it cannot be read.
std::string ReadName(uint32_t p) {
    std::string name;
    for (int i = 0; i < 31; ++i) {
        uint8_t c = 0;
        if (!Read8(p + i, c) || !c) break;
        name += char(c);
    }
    return name;
}

// gfSceneManager (as Project+ finds it): +0x04 the current scene, +0x10 the current sequence; each
// starts with a pointer to its name.
std::string CurrentName(uint32_t offset) {
    uint32_t p = 0;
    if (!Memory::TryRead32(kSequenceRoot, p) || !PlausiblePointer(p)) return {};
    if (!Memory::TryRead32(p + offset, p) || !PlausiblePointer(p)) return {};
    if (!Memory::TryRead32(p, p) || !PlausiblePointer(p)) return {};
    return ReadName(p);
}

// True while the Subspace Emissary's sequence (sqAdventure) runs.
bool InAdventure() {
    static std::string previous;
    const std::string name = CurrentName(0x10);
    if (previous != name) { previous = name; Log("sequence : " + name); }
    return name.rfind("sqAdventure", 0) == 0;
}

// The story's first step again (level 0x01AA....) after the run went further, or after it was
// lost: a new game.
bool NewGame(const Team& team) {
    if ((team.level >> 24) != 0x01) return false;
    if (g_run.lost) return true;
    return std::any_of(g_run.zones.begin(), g_run.zones.end(), [](uint32_t zone) { return (zone >> 8) != 0x01; });
}

bool AdvData(uint32_t& adv) {
    uint32_t global = 0;
    if (!Memory::TryRead32(kGameGlobal, global) || !PlausiblePointer(global)) return false;
    return Memory::TryRead32(global + 0x30, adv) && PlausiblePointer(adv);
}

bool ReadTeam(uint32_t adv, Team& team) {
    uint8_t v = 0;
    if (!Read8(adv + kSelCount, team.selCount) || team.selCount >= kMaxSel) return false;
    if (!Read8(adv + kSelIds + kMaxSel - 1, v)) return false;
    team.marked = v == kMark;
    if (!Read8(adv + kStockCount, v)) return false;
    team.stockCount = int8_t(v);
    if (team.stockCount < 0 || team.stockCount > kMaxStocks) return false;
    for (int i = 0; i < team.selCount; ++i) if (!Read8(adv + kSelIds + i, team.sel[i])) return false;
    for (int i = 0; i < team.stockCount; ++i) if (!Read8(adv + kStocks + 8 * i + 4, team.stock[i])) return false;
    return Memory::TryRead32(adv + kLevelId, team.level);
}

// The scene playing now (kept by OnFrame).
std::string g_scene;

// Every fighter in the list of selected fighters (the order they come in), the ones after the
// first in the stock entries: one life each.
bool WriteTeam(uint32_t adv, const std::vector<uint8_t>& kinds) {
    const int n = int(kinds.size()), reserve = n - 1;
    bool ok = Write8(adv + kSelCount, uint8_t(n)) && Write8(adv + kSelIndex, 0);
    for (int i = 0; i < kMaxSel; ++i) ok = ok && Write8(adv + kSelIds + i, i < n ? kinds[i] : 0xFF);
    ok = ok && Write8(adv + kSelIds + kMaxSel - 1, kMark);
    for (int i = 0; i < kMaxStocks; ++i) {
        ok = ok && Memory::TryWrite32(adv + kStocks + 8 * i, i < reserve ? 0u : 0xFFFFFFFFu);
        ok = ok && Write8(adv + kStocks + 8 * i + 4, i < reserve ? kinds[i + 1] : 0xFF);
    }
    return ok && Write8(adv + kStockCount, uint8_t(reserve)) && Write8(adv + kStockCount2, uint8_t(n));
}

// The story fighter a fighter of ours stands for (the permutation's inverse).
uint8_t StoryFighterOf(uint8_t ours) {
    const uint8_t c = Canonical(ours);
    for (uint8_t k : kPool) if (g_run.map[k] == c) return k;
    return 0xFF;
}

// While a level plays: lives lost show up as stock entries dropped from the front.
void MarkDead(uint8_t ours, const char* how) {
    const uint8_t story = StoryFighterOf(ours);
    if (story == 0xFF || g_run.status[story] != Recruited) return;  // only recruits can die (not the opening's guest)
    g_run.status[story] = Dead;
    Log(std::string("MORT : ") + Name(g_run.map[story]) + " (a la place de " + Name(story) + ", " + how + ")");
    Save();
}

// While a level plays: a life lost shows up as the first stock entry dropped; that fighter comes
// in and the one that was in play is dead.
bool HandleLostLives(const Team& before, const Team& now) {
    const int dropped = before.stockCount - now.stockCount;  // one life at a time: more is a reset
    if (dropped != 1 || now.selCount != before.selCount) return false;
    for (int i = 0; i < now.stockCount; ++i)
        if (now.stock[i] != before.stock[i + 1]) return false;
    if (g_active != 0xFF) MarkDead(g_active, "vie perdue");
    g_active = before.stock[0];
    if (g_reserve > 0) --g_reserve;
    return true;
}

std::string ListByStatus(Status status) {
    std::vector<uint8_t> kinds;
    for (uint8_t k : kPool) if (g_run.status[k] == status) kinds.push_back(g_run.map[k]);
    return kinds.empty() ? "personne" : Describe(kinds);
}

void ShowLostScreen(bool fullScreen, const std::string& reason) {
    std::lock_guard<std::mutex> lock(g_screenMutex);
    g_lostReason = reason;
    g_lostDead = ListByStatus(Dead);
    g_lostMissed = ListByStatus(Missed);
    g_lostZones = g_run.zones.size();
    g_lostScreenFrames = fullScreen ? kLostScreenFrames : 0;
}

// Zelda and Peach meet Kirby together; the story then goes on with one of them, the one the game
// chose. In a run, the one recruited (alive or dead) plays that part, whichever the game names.
uint8_t PrincessOf(uint8_t k) {
    constexpr uint8_t kPeach = 0x0D, kZelda = 0x0E;
    if (k != kPeach && k != kZelda) return k;
    const uint8_t other = k == kPeach ? kZelda : kPeach;
    const auto s = g_run.status[k], o = g_run.status[other];
    if (s == Missed && (o == Recruited || o == Dead)) return other;
    return k;
}

// The lives as the game holds them: each entry's fighter and state (0 named, 1 generic), and the
// team counter, for the log.
std::string DescribeLives(uint32_t adv) {
    uint8_t v = 0, total = 0, flags = 0;
    Read8(adv + kStockCount, v);
    Read8(adv + kStockCount2, total);
    Read8(adv + 0x606, flags);
    std::string out = "equipe de " + std::to_string(total) + ", flag " + Hex(flags, 2) + ", entrees :";
    for (int i = 0; i < int8_t(v) && i < kMaxStocks; ++i) {
        uint32_t state = 0;
        uint8_t kind = 0xFF;
        Memory::TryRead32(adv + kStocks + 8 * i, state);
        Read8(adv + kStocks + 8 * i + 4, kind);
        out += " " + std::string(kind == 0xFF ? "?" : Name(kind)) + "/" + std::to_string(int32_t(state));
    }
    return out;
}

void HandleNewTeam(uint32_t adv, const Team& team) {
    uint32_t levelId = 0;
    Memory::TryRead32(adv + kLevelId, levelId);
    const uint32_t zone = levelId >> 16;

    std::vector<uint8_t> story, raw;
    for (int i = 0; i < team.selCount; ++i) {
        raw.push_back(team.sel[i]);
        const uint8_t c = Canonical(team.sel[i]);
        if (c != 0xFF && std::find(story.begin(), story.end(), c) == story.end()) story.push_back(c);
    }
    if (story.empty()) return;  // a team with only special fighters (none in the pool): leave it
    // The princess Kirby saves is one role: the one the story gives later is the recruit of the two.
    {
        std::vector<uint8_t> roles;
        for (uint8_t k : story)
            if (std::find(roles.begin(), roles.end(), PrincessOf(k)) == roles.end()) roles.push_back(PrincessOf(k));
        story = roles;
    }

    // Everyone in the list is playable (step 03: Kirby and the princess saved, as in the game).
    std::vector<uint8_t> playable = story, stockKinds(team.stock.begin(), team.stock.begin() + team.stockCount);
    Log("niveau " + Hex(levelId, 8) + " : l'histoire donne " + Describe(raw) + " (vies du jeu : " + Describe(stockKinds) + ")");

    // The selection screen writes only the fighters picked there (one, with the level's lives): every
    // fighter the level let you play stays playable, the ones picked first.
    std::vector<uint8_t>& offered = g_offered[zone];
    for (uint8_t k : offered)
        if (std::find(playable.begin(), playable.end(), k) == playable.end()) playable.push_back(k);
    offered = playable;
    for (uint8_t k : playable)
        if (std::find(story.begin(), story.end(), k) == story.end()) story.push_back(k);

    constexpr uint8_t kMario = 0x00, kKirby = 0x06;
    const bool opening = std::none_of(kPool.begin(), kPool.end(), [](uint8_t k) { return g_run.status[k] == Recruited; });
    if (opening && std::find(story.begin(), story.end(), kKirby) != story.end() && g_run.status[kKirby] == Unknown) {
        // The opening's recruit is always Kirby; Mario, played as a guest until now, is missed.
        g_run.status[kKirby] = Recruited;
        g_run.zones.insert(zone);
        Log(std::string("RECRUE : ") + Name(g_run.map[kKirby]) + " (a la place de Kirby, la recrue de l'ouverture)");
        if (g_run.status[kMario] == Unknown) {
            g_run.status[kMario] = Missed;
            Log(std::string("rate : ") + Name(g_run.map[kMario]) + " (a la place de Mario, invite de l'ouverture)");
        }
    }
    const bool marioGuest = opening && g_run.status[kMario] == Unknown;

    // One recruit per level among the fighters not in the team: the ones met for the first time and
    // the ones missed before (met again, they can be recruited this time).
    std::vector<uint8_t> fresh;
    for (uint8_t k : story)
        if ((g_run.status[k] == Unknown || g_run.status[k] == Missed) && !(marioGuest && k == kMario)) fresh.push_back(k);
    if (!fresh.empty()) {
        const bool canRecruit = g_run.zones.insert(zone).second;
        size_t pick = fresh.size();
        if (canRecruit) pick = std::uniform_int_distribution<size_t>(0, fresh.size() - 1)(g_run.rng);
        for (size_t i = 0; i < fresh.size(); ++i) {
            const uint8_t k = fresh[i];
            const bool again = g_run.status[k] == Missed;
            if (i != pick && again) continue;  // still missed: nothing new to say
            g_run.status[k] = (i == pick) ? Recruited : Missed;
            Log(std::string(i == pick ? "RECRUE : " : "rate : ") + Name(g_run.map[k]) + " (a la place de " + Name(k) +
                (again ? ", rencontre a nouveau" : "") + ")");
        }
    }

    std::vector<uint8_t> ours;
    for (uint8_t k : playable)
        if (g_run.status[k] == Recruited || (marioGuest && k == kMario)) ours.push_back(g_run.map[k]);
    if (marioGuest && std::find(playable.begin(), playable.end(), kMario) != playable.end())
        Log(std::string("invite : ") + Name(g_run.map[kMario]) + " (a la place de Mario, en attendant Kirby)");
    if (ours.empty()) {
        g_run.lost = true;
        Save();
        Log("RUN PERDU : plus aucun personnage vivant pour ce niveau. Nouvelle partie = nouveau run.");
        ShowLostScreen(true, "Plus aucun personnage vivant pour affronter ce niveau.");
        return;
    }
    if (!WriteTeam(adv, ours)) { Log("erreur : impossible d'ecrire l'equipe"); return; }
    g_active = ours.front();
    g_ours = ours;
    g_reserve = int(ours.size()) - 1;

    // The first fighter may already sit in the match setup (gmGlobalModeMelee player 1).
    uint32_t global = 0, melee = 0;
    if (Memory::TryRead32(kGameGlobal, global) && Memory::TryRead32(global + 0x08, melee) && PlausiblePointer(melee)) {
        uint8_t first = 0;
        if (Read8(melee + 0x98, first) && Canonical(first) == Canonical(raw.front()))
            Write8(melee + 0x98, ours.front());
    }
    Save();
    Log("equipe : " + Describe(ours));
}

// What a story fighter is in this run, for the character select.
std::string StandInText(uint8_t storyKind) {
    const uint8_t c = PrincessOf(Canonical(storyKind));
    if (c == 0xFF) return "";
    uint32_t adv = 0, level = 0;
    const bool recruitTaken = AdvData(adv) && Memory::TryRead32(adv + kLevelId, level) && g_run.zones.count(level >> 16) != 0;
    const char* state = "";
    switch (g_run.status[c]) {
        case Recruited: state = "recrue"; break;
        case Dead: state = "mort"; break;
        default: state = recruitTaken ? "rate" : "peut etre recrute"; break;
    }
    return std::string(Name(storyKind)) + " = " + Name(g_run.map[c]) + " (" + state + ")";
}

// The Subspace Emissary's own character choice (Kirby or Mario at the start...) is drawn by
// sora_adv_menu_visual, during scAdvVisual. Its task keeps (fn_29_1120 moves the cursor,
// fn_29_21F0 writes the result back):
//   +0x190 s32  player 1's cursor (an index in the list below; player 2's area is 0xD8 further)
//   +0x26C      the choices, 0x14 bytes each, the fighter (gmCharacterKind, s8) first
//   +0x334 s32  the number of choices
//   +0x348      the adventure's selection data (sqAdventure + 0x24), where the result goes
// The task is found from that last pointer, near the selection data in memory.
constexpr uint32_t kVisCursor = 0x190, kVisList = 0x26C, kVisCount = 0x334, kVisParam = 0x348;

// sora_adv_menu_visual's code and data, at its home in this port: the task's vtable is in there.
constexpr uint32_t kVisModuleFrom = 0x940F64E0u, kVisModuleTo = 0x940FB2A0u;

bool PlausibleVisualTask(uint32_t task) {
    uint32_t idx = 0, count = 0, vtable = 0;
    if (!Memory::TryRead32(task + kVisCursor, idx) || !Memory::TryRead32(task + kVisCount, count)) return false;
    if (count < 1 || count > 16 || idx >= count) return false;
    // A task of that module: its vtable, among its first words, points into the module.
    bool ownVtable = false;
    for (uint32_t off = 0; off < 0x40 && !ownVtable; off += 4)
        ownVtable = Memory::TryRead32(task + off, vtable) && vtable >= kVisModuleFrom && vtable < kVisModuleTo;
    if (!ownVtable) return false;
    for (uint32_t i = 0; i < count; ++i) {
        uint8_t kind = 0xFF;
        if (!Read8(task + kVisList + i * 0x14, kind) || kind >= 0x40) return false;
    }
    return true;
}

std::vector<uint8_t> VisualChoices() {
    static uint32_t param = 0, task = 0;
    static bool reported = false;
    uint32_t mgr = 0, seq = 0, obj = 0;
    if (g_scene != "scAdvVisual") { param = task = 0; return {}; }
    if (!Memory::TryRead32(kSequenceRoot, mgr) || !PlausiblePointer(mgr)) return {};
    if (!Memory::TryRead32(mgr + 0x10, seq) || !PlausiblePointer(seq)) return {};
    if (!Memory::TryRead32(seq + 0x24, obj) || !PlausiblePointer(obj)) { param = task = 0; return {}; }
    static uint32_t scan = 0;
    if (obj != param) { param = obj; task = 0; reported = false; scan = 0x80000000u; }
    if (!task) {
        // Look for the task (its +0x348 points to the selection data) through MEM1 and MEM2, a
        // megabyte a frame, until the screen has made it.
        const uint32_t end = std::min<uint32_t>(scan + 0x00100000u, scan < 0x90000000u ? 0x81800000u : 0x94000000u);
        for (uint32_t a = scan; a < end && !task; a += 4) {
            uint32_t w = 0;
            if (!Memory::TryRead32(a, w)) break;
            if (w == obj && a >= kVisParam && PlausibleVisualTask(a - kVisParam)) task = a - kVisParam;
        }
        scan = end;
        if (scan >= 0x81800000u && scan < 0x90000000u) scan = 0x90000000u;
        if (scan >= 0x94000000u) {
            scan = 0x80000000u;
            if (!reported) { reported = true; Log("choix de l'aventure : ecran pas encore trouve"); }
        }
        if (task) {
            // What the screen holds, for the log: the count and the first entries of the list.
            uint32_t count = 0, cursor = 0;
            Memory::TryRead32(task + kVisCount, count);
            Memory::TryRead32(task + kVisCursor, cursor);
            std::string entries;
            for (uint32_t i = 0; i < 6; ++i) {
                std::string e;
                for (uint32_t b = 0; b < 0x14; b += 4) { uint32_t w = 0; Memory::TryRead32(task + kVisList + i * 0x14 + b, w); e += Hex(w, 8); }
                entries += " [" + e + "]";
            }
            Log("choix de l'aventure : ecran trouve (" + Hex(task, 8) + "), " + std::to_string(count) + " choix, curseur " +
                std::to_string(cursor) + ", liste" + entries);
        }
    }
    if (!task || !PlausibleVisualTask(task)) return {};
    // The cursor itself is not kept as a number (the game works it out from the pointer), so every
    // choice of the screen is listed.
    uint32_t count = 0;
    Memory::TryRead32(task + kVisCount, count);
    std::vector<uint8_t> kinds;
    for (uint32_t i = 0; i < count && i < 16; ++i) {
        uint8_t kind = 0xFF;
        if (Read8(task + kVisList + i * 0x14, kind) && kind < 0x40) kinds.push_back(kind);
    }
    return kinds;
}

// The fighter under the cursor on the character select, from the hook's mailbox.
void UpdateHover(bool sceneChanged) {
    uint32_t w = 0, list = 0;
    if (g_hover && !(Memory::TryRead32(g_hover, w) && w == kHoverMagic)) g_hover = 0;
    if (!g_hover) {
        static int wait = 0;
        if (wait > 0) { --wait; return; }
        wait = 300;  // look again in five seconds: the scan is long
        if (!Memory::TryRead32(kCodeListSlot, list) || !PlausiblePointer(list)) return;
        for (uint32_t a = list; a < list + 0x40000u; a += 4) {
            uint32_t before = 0;
            if (!Memory::TryRead32(a, w)) break;
            if (w == kHoverMagic && Memory::TryRead32(a - 4, before) && before == 0x48000015u) { g_hover = a; break; }
        }
        if (!g_hover) return;
        Log("bandeau de selection : crochet trouve");
    }
    if (sceneChanged || g_scene == "scMelee") {  // a new screen, or a fight: nothing hovered
        Memory::TryWrite32(g_hover + 8, 0xFFFFFFFFu);
        g_hoverLast = 0xFFFFFFFFu;
        g_visualShown = 0xFF;
        std::lock_guard<std::mutex> lock(g_screenMutex);
        g_hoverText.clear();
        return;
    }
    uint32_t sel = 0;
    if (!Memory::TryRead32(g_hover + 8, sel) || sel == g_hoverLast) return;
    g_hoverLast = sel;
    std::string text;
    if (sel < 0x40 && g_run.loaded && !g_run.lost && g_choice == Nuzlocke) {
        uint8_t kind = 0xFF;
        if (Read8(kSelchkindTable + sel * 16, kind) && kind != 0xFF) text = StandInText(kind);
        Log("survol : selection " + Hex(sel, 2) + " -> " + (kind < 0x2C ? Name(kind) : "?") + " (scene " + g_scene + ")");
    }
    std::lock_guard<std::mutex> lock(g_screenMutex);
    g_hoverText = text;
}

// Finds the hook's table in the code list and fills it: the stand-in of every story fighter while
// the run goes on, 0xFF (no change) otherwise.
void UpdateTable() {
    uint32_t list = 0;
    uint32_t w = 0;
    if (g_table && !(Memory::TryRead32(g_table, w) && w == kTableMagic)) { g_table = 0; g_tableWritten = false; }
    if (!g_table) {
        if (!Memory::TryRead32(kCodeListSlot, list) || !PlausiblePointer(list)) return;
        for (uint32_t a = list; a < list + 0x40000u; a += 4) {
            uint32_t before = 0;
            if (!Memory::TryRead32(a, w)) break;
            if (w == kTableMagic && Memory::TryRead32(a - 4, before) && before == 0x48000049u) { g_table = a; break; }
        }
        if (!g_table) return;
        Log("code Gecko trouve");
    }
    std::array<uint8_t, 0x40> table;
    table.fill(0xFF);
    if (g_run.loaded && !g_run.lost) {
        // A missed or dead fighter the story still imposes (Mario against the Primids...) has no
        // place of its own: one of the living team comes instead, the first of the team in play.
        uint8_t standIn = 0xFF;
        for (uint8_t ours : g_ours) {
            const uint8_t story = StoryFighterOf(ours);
            if (story != 0xFF && g_run.status[story] == Recruited) { standIn = ours; break; }
        }
        if (standIn == 0xFF)
            for (uint8_t k : kPool) if (g_run.status[k] == Recruited) { standIn = g_run.map[k]; break; }
        // A fighter met for the first time in a level whose recruit is already drawn (Peach against the
        // Primids, after Kirby) will be missed: no stand-in of its own either.
        uint32_t adv = 0, level = 0;
        const bool recruitTaken = AdvData(adv) && Memory::TryRead32(adv + kLevelId, level) && g_run.zones.count(level >> 16) != 0;
        for (uint8_t k = 0; k < 0x40; ++k) {
            const uint8_t c = PrincessOf(Canonical(k));
            if (c == 0xFF) continue;
            // A missed fighter met again can still be this level's recruit, like a new one.
            const bool gone = g_run.status[c] == Dead || ((g_run.status[c] == Unknown || g_run.status[c] == Missed) && recruitTaken);
            table[k] = gone ? standIn : g_run.map[c];
        }
    }
    if (g_tableWritten && table == g_tableShadow) return;
    for (int i = 0; i < 0x40; ++i) Write8(g_table + 4 + i, table[i]);
    g_tableShadow = table;
    g_tableWritten = true;
}

// One life per fighter: when a fight starts, sora_adv_stage (fn_40_1048C, at its home in this port)
// rebuilds the stock entries and adds one generic life (the same fighter again) per one it counted,
// with `addi r0, r27, 1` at 0x9412A944. While the nuzlocke runs, that instruction becomes
// `mr r0, r27`: no generic life. The port's code-patch guard sees the change and runs the function
// in its interpreter; a normal game gets the original back. Recorded as a patch, so the port writes
// it back when it links the module again (each load), before its code runs.
constexpr uint32_t kLivesSite = 0x9412A944u, kLivesOriginal = 0x381B0001u, kLivesPatched = 0x7F60DB78u;

void UpdateLivesPatch(bool on) {
    uint32_t word = 0;
    if (!Memory::TryRead32(kLivesSite, word)) return;
    const uint32_t want = on ? kLivesPatched : kLivesOriginal;
    if (word == want || (word != kLivesOriginal && word != kLivesPatched)) return;  // done, or not the module's code
    if (!Memory::TryWrite32(kLivesSite, want)) return;
    // Known to the port as a patch, so linking the module again (each load) writes it back at once.
    uint32_t raw = 0;
    std::memcpy(&raw, Memory::GetPointer(kLivesSite, 4), 4);  // the word as the guest stores it
    GuestCodePatch::RecordPatch(kLivesSite, raw);
    GuestCodePatch::NoteWrite(kLivesSite);
    GuestCodePatch::Sync();
    Log(on ? "vies : une par personnage (code du jeu modifie)" : "vies : comme le jeu normal");
}

} // namespace

const char* const* CheatLines() { return kCheat; }

bool FolderExists() {
    std::error_code ec;
    return fs::is_directory(Folder(), ec);
}

void OnFrame() noexcept {
    try {
        if (DetClock::Enabled()) return;  // online play: every game must stay identical
        if (g_frame++ % 300 == 0) {
            std::error_code ec;
            const bool enabled = fs::is_directory(Folder(), ec);
            if (enabled && !g_enabled) Log("active");
            g_enabled = enabled;
        }
        if (!g_enabled) return;
        const bool wasInAdventure = g_inAdventure;
        g_inAdventure = InAdventure();
        if (!g_inAdventure) { g_haveLast = false; g_choice = Ask; UpdateLivesPatch(false); return; }
        if (!wasInAdventure) g_choice = Ask;  // every start of the Subspace Emissary asks again
        if (!g_run.loaded) Load();
        UpdateLivesPatch(g_choice == Nuzlocke && !g_run.lost);
        if (g_choice != Nuzlocke) {
            // Waiting for the answer, or a normal game: the hook changes nobody, no team is touched.
            const bool lost = g_run.lost;
            g_run.lost = true;  // UpdateTable leaves every fighter alone for a lost run
            UpdateTable();
            g_run.lost = lost;
            g_haveLast = false;
            return;
        }

        // Two seconds into a fight: the lives as the fight really has them (after the stage's rebuild).
        static int fightCheck = 0;
        if (fightCheck > 0 && --fightCheck == 0) {
            uint32_t a = 0;
            Team t;
            if (AdvData(a) && ReadTeam(a, t)) {
                std::vector<uint8_t> st(t.stock.begin(), t.stock.begin() + t.stockCount);
                Log("vies apres le debut du combat : " + std::to_string(t.stockCount + 1) + " (" + Describe(st) + " en reserve) [" + DescribeLives(a) + "]");
            }
        }

        // The game over screen: the fighter that was in play has lost the last life.
        static std::string scene;
        const std::string now = CurrentName(0x04);
        if (now != scene) {
            scene = now;
            g_scene = now;
            UpdateHover(true);
            uint32_t site = 0;
            Memory::TryRead32(kLivesSite, site);
            Log("scene : " + scene + " (vies generiques : " +
                (site == kLivesPatched ? "coupees" : site == kLivesOriginal ? "actives" : "module absent") + ")");
            if (scene == "scMelee") fightCheck = 120;
            if (scene == "scAdvGameover" && g_active != 0xFF && !g_run.lost) {
                MarkDead(g_active, "game over");
                g_active = 0xFF;
            }
        }

        uint32_t adv = 0;
        Team team;
        UpdateHover(false);
        {
            const std::vector<uint8_t> kinds =
                (g_run.loaded && !g_run.lost && g_choice == Nuzlocke) ? VisualChoices() : std::vector<uint8_t>{};
            static std::vector<uint8_t> shown;
            if (kinds != shown || g_visualShown != (kinds.empty() ? 0xFF : kinds.front())) {  // the band was cleared
                shown = kinds;
                g_visualShown = kinds.empty() ? 0xFF : kinds.front();
                std::string text;
                for (uint8_t k : kinds) {
                    const std::string line = StandInText(k);
                    if (!line.empty()) text += (text.empty() ? "" : "\n") + line;
                }
                std::lock_guard<std::mutex> lock(g_screenMutex);
                g_hoverText = text;
            }
        }
        if (!AdvData(adv) || !ReadTeam(adv, team)) { UpdateTable(); return; }
        // A new game shows in the level id before the team is written: draw now, so the hook
        // already gives the new stand-ins.
        if (g_haveLast && team.level != g_last.level && NewGame(team)) {
            Log("nouvelle partie de l'Univers subspatial : nouveau tirage");
            NewRun();
        }
        if (g_haveLast) g_last.level = team.level;
        UpdateTable();
        if (g_haveLast && team == g_last) return;

        if (!team.marked && team.selCount > 0 && NewGame(team)) {
            Log("nouvelle partie de l'Univers subspatial : nouveau tirage");
            NewRun();
        }
        if (g_run.lost) { g_last = team; g_haveLast = true; return; }

        if (!team.marked) {
            // The game wrote a team (or this is a team it wrote before this mod was running).
            g_active = 0xFF;
            if (team.selCount > 0) {
                HandleNewTeam(adv, team);
                ReadTeam(adv, team);
            }
        } else if (g_haveLast && !HandleLostLives(g_last, team)) {
            std::vector<uint8_t> sel(team.sel.begin(), team.sel.begin() + team.selCount);
            std::vector<uint8_t> stocks(team.stock.begin(), team.stock.begin() + team.stockCount);
            if (sel == g_ours) {
                // The game rebuilt the lives when the fight started (one life per fighter with the hook).
                Log("vies en jeu : " + std::to_string(team.stockCount + 1) + " (" + Describe(stocks) + " en reserve) [" + DescribeLives(adv) + "]");
            } else {
                Log("changement d'equipe non interprete, laisse tel quel : " + Describe(sel) +
                    " (reserve : " + Describe(stocks) + ")");
            }
        }
        g_haveLast = true;
        g_last = team;
    } catch (...) {
        // Never take the game down: a failure here only means no nuzlocke this frame.
    }
}

bool PromptOpen() noexcept { return g_enabled && g_inAdventure && g_choice == Ask; }

namespace {
void DrawPrompt() {
    const ImGuiViewport* viewport = ImGui::GetMainViewport();
    const float scale = std::max(1.0f, viewport->Size.y / 720.0f);
    const MenuKit::Nav nav = MenuKit::ReadNav();
    if (nav.left || nav.up) g_promptFocus = 0;
    if (nav.right || nav.down) g_promptFocus = 1;
    int chosen = nav.confirm ? g_promptFocus : -1;

    ImGui::SetNextWindowPos(viewport->Pos);
    ImGui::SetNextWindowSize(viewport->Size);
    ImGui::SetNextWindowBgAlpha(0.88f);
    ImGui::SetNextWindowFocus();
    if (ImGui::Begin("NuzlockeChoix", nullptr, ImGuiWindowFlags_NoDecoration | ImGuiWindowFlags_NoSavedSettings |
                                                   ImGuiWindowFlags_NoNav | ImGuiWindowFlags_NoMove)) {
        auto centered = [&](const std::string& text, float fontScale, ImVec4 color) {
            ImGui::SetWindowFontScale(scale * fontScale);
            const ImVec2 size = ImGui::CalcTextSize(text.c_str());
            ImGui::SetCursorPosX((viewport->Size.x - size.x) * 0.5f);
            ImGui::TextColored(color, "%s", text.c_str());
        };
        const ImVec4 gold(1.0f, 0.82f, 0.35f, 1.0f), white(1, 1, 1, 1), grey(0.75f, 0.75f, 0.75f, 1.0f);
        ImGui::SetCursorPosY(viewport->Size.y * 0.25f);
        centered("UNIVERS SUBSPATIAL", 3.0f, gold);
        ImGui::Dummy(ImVec2(0, 16.0f * scale));
        centered("Comment veux-tu jouer ?", 1.6f, white);
        ImGui::Dummy(ImVec2(0, 8.0f * scale));
        std::string run = "Pas de run en cours : un tirage sera fait au premier niveau.";
        if (g_run.loaded && !g_run.lost) {
            int alive = 0;
            for (uint8_t k : kPool) alive += g_run.status[k] == Recruited;
            if (std::any_of(kPool.begin(), kPool.end(), [](uint8_t k) { return g_run.status[k] != Unknown; }))
                run = "Run en cours : " + std::to_string(alive) + " recrue(s) en vie. Une nouvelle partie refait le tirage.";
        }
        centered(run, 1.1f, grey);
        ImGui::Dummy(ImVec2(0, 30.0f * scale));

        ImGui::SetWindowFontScale(scale * 1.5f);
        const char* labels[2] = {"Nuzlocke randomizer", "Partie normale"};
        const float width = 320.0f * scale, height = 64.0f * scale, gap = 40.0f * scale;
        ImGui::SetCursorPosX((viewport->Size.x - 2 * width - gap) * 0.5f);
        for (int i = 0; i < 2; ++i) {
            if (i == 1) ImGui::SameLine(0, gap);
            const bool focused = g_promptFocus == i;
            ImGui::PushStyleColor(ImGuiCol_Button, focused ? ImVec4(0.85f, 0.45f, 0.10f, 1) : ImVec4(0.17f, 0.20f, 0.31f, 1));
            ImGui::PushStyleColor(ImGuiCol_ButtonHovered, ImVec4(0.95f, 0.55f, 0.15f, 1));
            ImGui::PushStyleColor(ImGuiCol_ButtonActive, ImVec4(1.0f, 0.65f, 0.2f, 1));
            if (ImGui::Button(labels[i], ImVec2(width, height))) chosen = i;
            if (ImGui::IsItemHovered()) g_promptFocus = i;
            ImGui::PopStyleColor(3);
        }
        ImGui::Dummy(ImVec2(0, 24.0f * scale));
        centered("Gauche / Droite : choisir    A / Entree : valider", 1.0f, grey);
    }
    ImGui::End();
    if (chosen >= 0) {
        g_choice = chosen == 0 ? Nuzlocke : Normal;
        Log(chosen == 0 ? "choix : nuzlocke randomizer" : "choix : partie normale (le mod ne change rien)");
    }
}
} // namespace

// The hovered fighter's stand-in, in a band at the top of the character select.
void DrawHover(const std::string& text) {
    const ImGuiViewport* viewport = ImGui::GetMainViewport();
    const float scale = std::max(1.0f, viewport->Size.y / 720.0f);
    ImGui::SetNextWindowPos(ImVec2(viewport->Pos.x + viewport->Size.x * 0.5f, viewport->Pos.y + 24.0f * scale), ImGuiCond_Always, ImVec2(0.5f, 0.0f));
    ImGui::SetNextWindowBgAlpha(0.8f);
    constexpr ImGuiWindowFlags kFlags = ImGuiWindowFlags_NoDecoration | ImGuiWindowFlags_NoInputs | ImGuiWindowFlags_AlwaysAutoResize |
        ImGuiWindowFlags_NoSavedSettings | ImGuiWindowFlags_NoFocusOnAppearing | ImGuiWindowFlags_NoNav;
    if (ImGui::Begin("NuzlockeSurvol", nullptr, kFlags)) {
        ImGui::SetWindowFontScale(scale * 1.6f);
        ImGui::TextColored(ImVec4(1.0f, 0.82f, 0.35f, 1.0f), "%s", text.c_str());
    }
    ImGui::End();
}

void DrawOverlay() noexcept {
    try {
        if (PromptOpen()) { DrawPrompt(); return; }
        if (!g_enabled || g_choice != Nuzlocke) return;
        std::lock_guard<std::mutex> lock(g_screenMutex);
        if (!g_run.lost) {
            if (!g_hoverText.empty()) DrawHover(g_hoverText);
            return;
        }
        const ImGuiViewport* viewport = ImGui::GetMainViewport();
        const float scale = std::max(1.0f, viewport->Size.y / 720.0f);
        constexpr ImGuiWindowFlags kFlags = ImGuiWindowFlags_NoDecoration | ImGuiWindowFlags_NoInputs |
            ImGuiWindowFlags_NoSavedSettings | ImGuiWindowFlags_NoFocusOnAppearing | ImGuiWindowFlags_NoNav;

        if (g_lostScreenFrames > 0) {
            --g_lostScreenFrames;
            ImGui::SetNextWindowPos(viewport->Pos);
            ImGui::SetNextWindowSize(viewport->Size);
            ImGui::SetNextWindowBgAlpha(0.88f);
            if (ImGui::Begin("NuzlockeRunPerdu", nullptr, kFlags)) {
                auto centered = [&](const std::string& text, float fontScale, ImVec4 color) {
                    ImGui::SetWindowFontScale(scale * fontScale);
                    const float wrap = viewport->Size.x * 0.8f;
                    const ImVec2 size = ImGui::CalcTextSize(text.c_str(), nullptr, false, wrap);
                    ImGui::SetCursorPosX((viewport->Size.x - size.x) * 0.5f);
                    ImGui::PushTextWrapPos(ImGui::GetCursorPosX() + wrap);
                    ImGui::TextColored(color, "%s", text.c_str());
                    ImGui::PopTextWrapPos();
                };
                const ImVec4 red(0.95f, 0.25f, 0.25f, 1.0f), white(1, 1, 1, 1), grey(0.75f, 0.75f, 0.75f, 1.0f);
                ImGui::SetCursorPosY(viewport->Size.y * 0.22f);
                centered("RUN PERDU", 4.0f, red);
                ImGui::Dummy(ImVec2(0, 12.0f * scale));
                centered(g_lostReason, 1.6f, white);
                ImGui::Dummy(ImVec2(0, 24.0f * scale));
                centered("Cimetière : " + g_lostDead, 1.3f, white);
                ImGui::Dummy(ImVec2(0, 6.0f * scale));
                centered("Ratés : " + g_lostMissed, 1.3f, grey);
                ImGui::Dummy(ImVec2(0, 6.0f * scale));
                centered("Niveaux avec une recrue : " + std::to_string(g_lostZones), 1.3f, grey);
                ImGui::Dummy(ImVec2(0, 36.0f * scale));
                centered("Pour un nouveau run : commence une nouvelle partie de l'Univers subspatial.", 1.0f, grey);
            }
            ImGui::End();
            return;
        }
        if (!g_inAdventure) return;
        ImGui::SetNextWindowPos(ImVec2(viewport->Pos.x + viewport->Size.x * 0.5f, viewport->Pos.y + 12.0f * scale),
                                ImGuiCond_Always, ImVec2(0.5f, 0.0f));
        ImGui::SetNextWindowBgAlpha(0.7f);
        if (ImGui::Begin("NuzlockeBandeau", nullptr, kFlags | ImGuiWindowFlags_AlwaysAutoResize)) {
            ImGui::SetWindowFontScale(scale * 1.2f);
            ImGui::TextColored(ImVec4(0.95f, 0.25f, 0.25f, 1.0f), "Nuzlocke : run perdu");
        }
        ImGui::End();
    } catch (...) {
    }
}

} // namespace SseNuzlocke
