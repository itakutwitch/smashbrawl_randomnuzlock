#pragma once

// Subspace Emissary nuzlocke randomizer (RSBE01 rev 1).
// Called once per frame from the VI retrace; does nothing unless the folder
// UserData\Nuzlocke exists. See sse_nuzlocke.cpp for the rules and the memory layout.
namespace SseNuzlocke {
void OnFrame() noexcept;
// Draws the "run lost" screen (ImGui; from settings_overlay::Draw).
void DrawOverlay() noexcept;
// The Gecko code the mod needs (added to the cheats and switched on while UserData\Nuzlocke exists):
// the fighters a level imposes are swapped for their stand-ins the moment the game sets them.
inline constexpr const char* kCheatName = "Nuzlocke SSE v8 (ne pas desactiver)";
const char* const* CheatLines();  // the code's lines, ended by nullptr
bool FolderExists();
// The question asked when the Subspace Emissary starts (nuzlocke or a normal game) is on screen:
// the game's controls wait for the answer.
bool PromptOpen() noexcept;
}
