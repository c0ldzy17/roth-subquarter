import R3.QuarterClosure
import R3.PaidEpochRich

/-! Unconditional subquarter estimates for the integer Roth number and every eligible set. -/
namespace R3.CheckedQuarter

theorem local_gain (ε : ℝ) (he : 0<ε) (es : ε≤10) : QuarterInterval.Local ε :=
  QuarterHistory.local_of_rich UniformRichLens.epochFee (fun {N s} => @UniformRichLens.paid_entry N s) ε he es

theorem all_subquarter : Statements.AllSubquarterBounds :=
  QuarterInterval.all_subquarter local_gain

theorem sets_subquarter : ∀ s : ℝ, s<1/4 → IntervalBounds.SetBound s :=
  QuarterInterval.interval_sets local_gain

end R3.CheckedQuarter
