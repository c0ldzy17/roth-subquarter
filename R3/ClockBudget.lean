import R3.FinePhysicalShell

namespace R3.CarrierClock
open FinePhysicalShell (scaleDiv)
def budget (d H : ℕ) := (H+1)*scaleDiv d
theorem budget_pos (d H : ℕ) : 0<budget d H := by unfold budget scaleDiv; positivity
end R3.CarrierClock
