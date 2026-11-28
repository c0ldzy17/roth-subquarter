import R3.EpochMark

/-! An epoch extracted at its own order cap also supplies precisely the
same rich call at any larger global cap. All physical data stay definitionally equal. -/

namespace R3.EpochMark
open ColdPhysicalState (Node)
open RealShiftLaw (Law)
variable {n : ℕ} [NeZero n] {ν : Law (ZMod n)} {W K B B' c δ L : ℝ}
    {H : ℕ} {node : Node n}

theorem xmin_antitone (hB : 2≤B) (bb : B≤B') : xmin B' c≤xmin B c := by
  unfold xmin
  apply min_le_min_left
  apply one_div_le_one_div_of_le (by linarith)
  linarith

def widen (hB : 2≤B) (bb : B≤B') (hd : 0≤δ) (hl : 1≤L)
    (r : RichCall ν W K B c δ L H node) : RichCall ν W K B' c δ L H node where
  j := r.j
  T := r.T
  t := r.t
  q := r.q
  d := r.d
  x := r.x
  live := r.live
  cutoff_le := (sub_le_sub_right (cutoff_mono (by linarith only [hB]) bb hd hl) 1).trans_lt r.cutoff_le
  jK := r.jK
  level := r.level
  size := r.size
  lowOrder := r.lowOrder
  boundOrder := r.boundOrder.trans bb
  conjugate := r.conjugate
  gap := r.gap
  minSlope := (xmin_antitone hB bb).trans r.minSlope
  maxSlope := r.maxSlope
  z := r.z
  rich := r.rich

theorem widen_choice (hB : 2≤B) (bb : B≤B') (hd : 0≤δ) (hl : 1≤L)
    (r : RichCall ν W K B c δ L H node) : (widen hB bb hd hl r).z=r.z := rfl

end R3.EpochMark
