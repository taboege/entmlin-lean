module

public import Entropic.Obstruction
public import Entropic.Rank

/-! Direct evaluation of the ranks in the two diagonal arguments. -/

@[expose] public section

namespace Entropic

set_option maxHeartbeats 4000000 in
theorem checked : ∀ t ∈ Obstruction.checks, rankM t.1.toFinset = t.2 := by
  decide +kernel

end Entropic
