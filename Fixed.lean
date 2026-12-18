import Mathlib.Data.Finset.Card
open Finset
namespace Fixed
abbrev W := Finset ℕ
-- A test occurrence has an index in Q. Pools can repeat.
def yes (Q : W) (pool : ℕ → W) (s : W) := Q.filter fun i => (s ∩ pool i).Nonempty
def Works (U : W) (g : ℕ) (Q : W) (pool : ℕ → W) :=
  ∀ Y ⊆ Q, (∃ a : W, a.card = g ∧ ∀ s ⊆ U, yes Q pool s = Y → a ⊆ s) ∨
    ∃ r < g, ∀ s ⊆ U, yes Q pool s = Y → s.card = r

theorem lower (U : W) (g : ℕ) (pos : 0 < g) (Q : W) (pool : ℕ → W)
    (ok : Works U g Q pool) : U.card ≤ Q.card := by
  have step (s : W) (sub : s ⊆ U) (live : s.Nonempty) :
      ∃ i ∈ s, yes Q pool (s.erase i) ≠ yes Q pool s := by
    rcases ok (yes Q pool s) (filter_subset _ _) with ⟨A,z,h⟩|⟨r,_,h⟩
    · obtain ⟨i,m⟩ := card_pos.mp (show 0 < A.card by omega)
      exact ⟨i,h s sub rfl m,fun e => not_mem_erase _ _
        (h _ ((erase_subset i s).trans sub) e m)⟩
    obtain ⟨i,m⟩ := live
    refine ⟨i,m,fun e => ?_⟩
    have a := h s sub rfl
    have b := h _ ((erase_subset i s).trans sub) e
    rw [card_erase_of_mem m] at b
    have := card_pos.mpr (show s.Nonempty from ⟨i,m⟩)
    omega
  have count (s : W) (sub : s ⊆ U) : s.card ≤ (yes Q pool s).card := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      by_cases live : s.Nonempty
      · obtain ⟨i,m,e⟩ := step s sub live
        have h := ih (s.erase i) (erase_ssubset m) ((erase_subset _ _).trans sub)
        have mono : yes Q pool (s.erase i) ⊆ yes Q pool s := by
          intro j hj
          obtain ⟨u,v⟩ := mem_filter.mp hj
          exact mem_filter.mpr ⟨u,v.mono (inter_subset_inter (erase_subset _ _) (Subset.refl _))⟩
        have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mono,e⟩)
        rw [card_erase_of_mem m] at h
        omega
      simp [not_nonempty_iff_eq_empty.mp live]
  exact (count U (Subset.refl _)).trans (card_le_card (filter_subset _ _))

theorem upper (U : W) (g : ℕ) : Works U g U (fun i => {i}) := by
  intro Y _
  have eq (s : W) (m : s ⊆ U) (e : yes U (fun i => {i}) s = Y) : s = Y := by
    rw [← e]; ext i
    simp [yes,Finset.Nonempty]
    exact fun h => m h
  by_cases z : g ≤ Y.card
  · obtain ⟨A,h,c⟩ := exists_subset_card_eq z
    exact Or.inl ⟨A,c,fun s m e => (eq s m e).symm ▸ h⟩
  exact Or.inr ⟨Y.card,by omega,fun s m e => congrArg Finset.card (eq s m e)⟩
#print axioms lower
#print axioms upper
