#pragma once

// Subspace Emissary nuzlocke randomizer (RSBE01 rev 1).
// Called once per frame from the VI retrace; does nothing unless the folder
// UserData\Nuzlocke exists. See sse_nuzlocke.cpp for the rules and the memory layout.
namespace SseNuzlocke {
void OnFrame() noexcept;
}
