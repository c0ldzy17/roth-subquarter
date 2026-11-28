import R3.QuarterLocal
import R3.QuarterInterval

/-! Close the global numerical bounds from the uniform physical rich-branch estimate. -/
namespace R3.QuarterHistory

theorem local_of_rich (fee : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (pay : QuarterRichInterface.Available fee)
    (ε : ℝ) (he : 0<ε) (es : ε≤10) : QuarterInterval.Local ε := by
  obtain ⟨α,C,L₀,ap,c2,go⟩ := large_local fee pay he es
  exact QuarterInterval.from_large (L₀:=L₀) ap c2 go

theorem all_of_rich (fee : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (pay : QuarterRichInterface.Available fee) :
    Statements.AllSubquarterBounds :=
  QuarterInterval.all_subquarter (local_of_rich fee pay)

end R3.QuarterHistory
