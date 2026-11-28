import R3.Bohr

/-! Extraction of a maximal family whose distinct subset sums remain
separated by a frequency neighborhood, and its signed-span conclusion. -/

open scoped BigOperators
open Finset
namespace R3.Bohr

variable {H : Type*} [AddCommGroup H] [DecidableEq H]

/-- Distinct subset sums of F have differences outside Ω. -/
def separated (Ω : Set H) (F : Finset H) : Prop :=
  ∀ P ⊆ F, ∀ Q ⊆ F, (∑ p ∈ P,p)-(∑ q ∈ Q,q) ∈ Ω → P=Q

/-- A signed subset sum, up to an error term from Ω. -/
def nearSpan (Ω : Set H) (F : Finset H) (x : H) : Prop :=
  ∃ c∈Ω, ∃ P⊆F, ∃ Q⊆F, x=c+(∑ p ∈ P,p)-(∑ q ∈ Q,q)

private theorem separated_insert {Ω : Set H} (sym : ∀ z∈Ω, -z∈Ω) {F : Finset H}
    (good : separated Ω F) {x : H} (away : ¬nearSpan Ω F x) :
    separated Ω (insert x F) := by
  intro P hP Q hQ hit
  have del (V : Finset H) (hV : V ⊆ insert x F) : V.erase x ⊆ F := by
    intro t ht
    exact (mem_insert.mp (hV (mem_of_mem_erase ht))).resolve_left (ne_of_mem_erase ht)
  have nod (V : Finset H) (hV : V ⊆ insert x F) (hn : x ∉ V) : V ⊆ F := by
    simpa [erase_eq_of_notMem hn] using del V hV
  by_cases hp : x ∈ P
  · have p := sum_erase_add P (fun z : H => z) hp
    by_cases hq : x ∈ Q
    · have q := sum_erase_add Q (fun z : H => z) hq
      have ident : (∑ u ∈ P.erase x,u)-(∑ v ∈ Q.erase x,v) =
          (∑ u ∈ P,u)-(∑ v ∈ Q,v) := by rw [← p,← q]; abel
      have e := good (P.erase x) (del _ hP) (Q.erase x) (del _ hQ) (ident.symm ▸ hit)
      have := congrArg (insert x) e
      simpa [insert_erase hp, insert_erase hq] using this
    · exfalso
      apply away
      refine ⟨(∑ u ∈ P,u)-(∑ v ∈ Q,v),hit,Q,nod _ hQ hq,P.erase x,del _ hP,?_⟩
      rw [← p]
      abel
  · by_cases hq : x ∈ Q
    · have q := sum_erase_add Q (fun z : H => z) hq
      exfalso
      apply away
      refine ⟨-((∑ u ∈ P,u)-(∑ v ∈ Q,v)),sym _ hit,P,nod _ hP hp,Q.erase x,del _ hQ,?_⟩
      rw [← q]
      abel
    · exact good P (nod _ hP hp) Q (nod _ hQ hq) hit

/-- A maximal separated subset of Δ spans every frequency of Δ modulo Ω.
No dimension, cardinality, or spectrum-selection oracle is used. -/
theorem exists_separated_spanning (Ω : Set H) (zeroΩ : 0∈Ω) (sym : ∀ z∈Ω,-z∈Ω)
    (Δ : Finset H) : ∃ F⊆Δ, separated Ω F ∧ ∀ x∈Δ, nearSpan Ω F x := by
  classical
  let candidates := Δ.powerset.filter (separated Ω)
  have emp : separated Ω (∅ : Finset H) := by
    intro P hP Q hQ _
    have hp := subset_empty.mp hP
    have hq := subset_empty.mp hQ
    simp [hp,hq]
  have contains : candidates.Nonempty := ⟨∅, by simp [candidates,emp]⟩
  obtain ⟨F,hF,hmax⟩ := candidates.exists_max_image Finset.card contains
  obtain ⟨hf,hgood⟩ := mem_filter.mp hF
  have hsub := mem_powerset.mp hf
  refine ⟨F,hsub,hgood,fun x hx => ?_⟩
  by_contra no
  have hn : x∉F := by
    intro xF
    apply no
    exact ⟨0,zeroΩ,{x}, by simpa using xF,∅,empty_subset F, by simp⟩
  have bigger : insert x F ∈ candidates := by
    apply mem_filter.mpr
    exact ⟨mem_powerset.mpr (insert_subset hx hsub),separated_insert sym hgood no⟩
  have bound := hmax (insert x F) bigger
  simp [card_insert_of_notMem hn] at bound

end R3.Bohr
