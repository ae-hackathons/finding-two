import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
open Finset
namespace Two
abbrev W := Finset ℕ
abbrev P := W → Prop
def All (U : W) : P := fun s => s ⊆ U
inductive Solve : ℕ → P → Prop
| count {p : P} (r : ℕ) (lt : r < 2) (ok : ∀ s, p s → s.card = r) : Solve 0 p
| pair {p : P} (A : W) (two : A.card = 2) (ok : ∀ s, p s → A ⊆ s) : Solve 0 p
| ask {d : ℕ} {p : P} (Q : W)
    (yes : Solve d fun s => p s ∧ (s ∩ Q).Nonempty)
    (no : Solve d fun s => p s ∧ ¬ (s ∩ Q).Nonempty) : Solve (d+1) p

lemma capacity {d : ℕ} {p : P} (w : Solve d p) (F : Finset W)
    (ok : ∀ s ∈ F, p s ∧ s.card ≤ 2) (un : ∀ s ∈ F, ∀ t ∈ F, p (s ∪ t)) :
    F.card ≤ 2^d := by
  classical
  induction w generalizing F with
  | count r _ h =>
    rw [pow_zero,card_le_one]
    intro s hs t ht
    have u := h _ (un s hs t ht)
    have e := h s (ok s hs).1
    have g := h t (ok t ht).1
    exact (eq_of_subset_of_card_le (subset_union_left (s₂:=t)) (by omega)).trans
      (eq_of_subset_of_card_le subset_union_right (by omega)).symm
  | pair A two h =>
    rw [pow_zero,card_le_one]
    intro s hs t ht
    have all : ∀ u ∈ F, A = u := fun u hu =>
      eq_of_subset_of_card_le (h u (ok u hu).1) ((ok u hu).2.trans_eq two.symm)
    exact (all s hs).symm.trans (all t ht)
  | @ask d p Q _ _ ih jh =>
    let Y := F.filter fun s => (s ∩ Q).Nonempty
    have a := ih Y (by
      intro s hs
      obtain ⟨m,v⟩ := mem_filter.mp hs
      exact ⟨⟨(ok _ m).1,v⟩,(ok _ m).2⟩) (by
      intro s hs t ht
      obtain ⟨m,v⟩ := mem_filter.mp hs
      exact ⟨un _ m _ (mem_filter.mp ht).1,by rw [union_inter_distrib_right]; exact v.mono subset_union_left⟩)
    have no : ∀ s ∈ F \ Y, s ∈ F ∧ ¬ (s ∩ Q).Nonempty := by simp [Y]; tauto
    have b := jh (F \ Y) (by
      intro s hs
      obtain ⟨m,v⟩ := no _ hs
      exact ⟨⟨(ok _ m).1,v⟩,(ok _ m).2⟩) (by
      intro s hs t ht
      obtain ⟨m,v⟩ := no _ hs
      obtain ⟨n,z⟩ := no _ ht
      exact ⟨un _ m _ n,by simp [union_inter_distrib_right,v,z]⟩)
    have e := card_sdiff_add_card_eq_card (show Y ⊆ F from filter_subset _ _)
    rw [pow_succ]; omega

def small (U : W) := powersetCard 0 U ∪ powersetCard 1 U ∪ powersetCard 2 U
lemma spec (U s : W) : s ∈ small U ↔ s ⊆ U ∧ s.card ≤ 2 := by
  simp only [small,mem_union,mem_powersetCard]
  by_cases h : s ⊆ U <;> simp only [h,true_and,false_and,or_self]; omega
lemma size (U : W) : (small U).card = 1 + U.card + U.card*(U.card-1)/2 := by
  have a : Disjoint (powersetCard 0 U) (powersetCard 1 U) := by
    simp only [disjoint_left,mem_powersetCard]; intros; omega
  have b : Disjoint (powersetCard 0 U ∪ powersetCard 1 U) (powersetCard 2 U) := by
    simp only [disjoint_left,mem_union,mem_powersetCard]; intros; omega
  unfold small
  rw [card_union_eq_card_add_card.mpr b,card_union_eq_card_add_card.mpr a]
  simp [card_powersetCard,Nat.choose_two_right]

lemma restrict {d : ℕ} {p : P} (w : Solve d p) {q : P} (sub : ∀ s, q s → p s) :
    Solve d q := by
  induction w generalizing q with
  | count r h f => exact .count r h (fun s e => f s (sub s e))
  | pair A h f => exact .pair A h (fun s e => f s (sub s e))
  | ask Q _ _ ih jh =>
    exact .ask Q (ih fun s h => ⟨sub s h.1,h.2⟩) (jh fun s h => ⟨sub s h.1,h.2⟩)

lemma volume {d : ℕ} {U : W} (w : Solve d (All U)) : (small U).card ≤ 2^d :=
  capacity w _ (fun s h => (spec U s).mp h)
    (fun s h t g => union_subset ((spec U s).mp h).1 ((spec U t).mp g).1)

lemma descend {d : ℕ} {U : W} (w : Solve (d+1) (All U)) :
    ∃ V, Solve d (All V) ∧ (small U).card ≤ 2^d + (small V).card := by
  cases w with
  | ask Q yes no =>
    let V := U \ Q
    refine ⟨V,restrict no ?_,?_⟩
    · intro s h
      exact ⟨Subset.trans h sdiff_subset,fun ⟨i,hi⟩ =>
        (mem_sdiff.mp (h (mem_inter.mp hi).1)).2 (mem_inter.mp hi).2⟩
    have good : ∀ s ∈ small U \ small V, (All U s ∧ (s ∩ Q).Nonempty) ∧ s.card ≤ 2 := by
      intro s hs
      obtain ⟨a,b⟩ := mem_sdiff.mp hs
      obtain ⟨su,sc⟩ := (spec U s).mp a
      refine ⟨⟨su,?_⟩,sc⟩
      by_contra bad
      exact b ((spec V s).mpr ⟨fun i hi => mem_sdiff.mpr ⟨su hi,fun e =>
        bad ⟨i,mem_inter.mpr ⟨hi,e⟩⟩⟩,sc⟩)
    have cap := capacity yes _ good (by
      intro s hs t ht
      exact ⟨union_subset (good s hs).1.1 (good t ht).1.1,
        by rw [union_inter_distrib_right]; exact (good s hs).1.2.mono subset_union_left⟩)
    have sub : small V ⊆ small U := by
      intro s hs
      obtain ⟨a,b⟩ := (spec _ _).mp hs
      exact (spec _ _).mpr ⟨a.trans sdiff_subset,b⟩
    have := card_sdiff_add_card_eq_card sub
    omega

lemma lowerSize (U : W) : U.card*U.card + U.card + 1 ≤ 2*(small U).card ∧
    2*(small U).card ≤ U.card*U.card + U.card + 2 := by
  rw [size,Nat.mul_sub,Nat.mul_one]
  have : U.card ≤ U.card*U.card := by nlinarith
  omega

lemma five {U : W} (w : Solve 4 (All U)) : U.card < 5 := by
  obtain ⟨V,h,b⟩ := descend w
  have c := volume h
  have v := lowerSize V
  have u := lowerSize U
  norm_num at *
  by_contra! bad
  have vv : V.card ≤ 3 := by by_contra! z; nlinarith
  nlinarith

theorem lower (k : ℕ) (U : W) (w : Solve (2*k+5) (All U)) : U.card+1 < 2^(k+3) := by
  induction k generalizing U with
  | zero =>
    obtain ⟨V,h,b⟩ := descend w
    have c := five h
    have v := lowerSize V
    have u := lowerSize U
    norm_num at *
    by_contra! bad
    nlinarith
  | succ k ih =>
    obtain ⟨V,h,b⟩ := descend w
    obtain ⟨T,g,c⟩ := descend h
    have e := ih T g
    have v := lowerSize T
    have u := lowerSize U
    let N := 2^(k+3)
    have big : 8 ≤ N := Nat.pow_le_pow_right (by decide : 2 > 0) (by omega : 3 ≤ k+3)
    have eq : 2^(2*k+5)*2 = N*N := by
      unfold N; rw [← pow_succ,← pow_add]; congr 1; omega
    change (small U).card ≤ 2^(2*k+5+1) + _ at b
    rw [pow_succ] at b
    rw [show k+1+3 = k+3+1 by omega,pow_succ]
    change T.card+1 < N at e
    change U.card+1 < N*2
    by_contra! bad
    have t : T.card*T.card ≤ (N-2)*(N-2) := Nat.mul_le_mul (by omega) (by omega)
    have t' := Nat.sub_add_cancel (by omega : 2 ≤ N)
    have g1 : N*2 ≤ U.card+1 := by omega
    have g2 := Nat.mul_le_mul g1 g1
    change (small V).card ≤ 2^(2*k+5) + _ at c
    have prod := Nat.mul_le_mul_right (U.card+N*2) bad
    nlinarith [congrArg (fun x => x*x) t']

-- Search within U. e = 1 reserves space for finding nothing.
lemma first (k d : ℕ) (p : P) (U : W) (e : ℕ) (he : e ≤ 1) (cap : U.card + e ≤ 2^k)
    (live : ∀ s, p s → e = 0 → (s ∩ U).Nonempty)
    (found : ∀ i ∈ U, Solve d (fun s => p s ∧ i ∈ s))
    (empty : Solve d (fun s => p s ∧ ¬ (s ∩ U).Nonempty)) :
    Solve (k+d) p := by
  induction k generalizing p U e with
  | zero =>
    rw [zero_add]
    rw [pow_zero] at cap
    by_cases h : U.Nonempty
    · obtain ⟨i,hi⟩ := h
      have c := card_pos.mpr (show U.Nonempty from ⟨i,hi⟩)
      apply restrict (found i hi)
      intro s hs
      obtain ⟨j,hj⟩ := live s hs (by omega)
      obtain ⟨a,b⟩ := mem_inter.mp hj
      have eq := card_le_one.mp (by omega : U.card ≤ 1) j b i hi
      exact ⟨hs,eq ▸ a⟩
    exact restrict empty fun s hs => ⟨hs,fun g => h (g.mono inter_subset_right)⟩
  | succ k ih =>
    rw [pow_succ] at cap
    rw [Nat.succ_add]
    obtain ⟨Q,hQ,cQ⟩ := exists_subset_card_eq (min_le_left U.card (2^k))
    apply Solve.ask Q
    · apply ih _ Q 0 (by decide) (by omega) (fun s h _ => h.2)
      · exact fun i hi => restrict (found i (hQ hi)) fun s h => ⟨h.1.1,h.2⟩
      exact restrict empty fun s h => False.elim (h.2 h.1.2)
    have pos : 0 < 2^k := Nat.two_pow_pos k
    have rem := card_sdiff_add_card_eq_card hQ
    apply ih _ (U \ Q) e he (by omega)
    · intro s h z
      obtain ⟨i,hi⟩ := live s h.1 z
      obtain ⟨a,b⟩ := mem_inter.mp hi
      exact ⟨i,mem_inter.mpr ⟨a,mem_sdiff.mpr ⟨b,fun t => h.2 ⟨i,mem_inter.mpr ⟨a,t⟩⟩⟩⟩⟩
    · exact fun i hi => restrict (found i (mem_sdiff.mp hi).1) fun s h => ⟨h.1.1,h.2⟩
    apply restrict empty
    intro s h
    refine ⟨h.1.1,?_⟩
    rintro ⟨i,hi⟩
    obtain ⟨a,b⟩ := mem_inter.mp hi
    exact h.2 ⟨i,mem_inter.mpr ⟨a,mem_sdiff.mpr ⟨b,fun t => h.1.2 ⟨i,mem_inter.mpr ⟨a,t⟩⟩⟩⟩⟩

theorem upper (k : ℕ) (U : W) (h : U.card+1 ≤ 2^k) : Solve (k+k) (All U) := by
  apply first k k _ U 1 (by decide) h (by simp)
  classical
  · intro i hi
    change Solve (k+0) _
    apply first k 0 _ (U.erase i) 1 (by decide) (by rw [card_erase_of_mem hi]; omega) (by simp)
    · intro j hj
      have ne := (mem_erase.mp hj).1
      exact .pair {j,i} (by simp [ne]) (fun s hs => insert_subset_iff.mpr ⟨hs.2,singleton_subset_iff.mpr hs.1.2⟩)
    · apply Solve.count 1 (by decide)
      intro s hs
      have eq : s = {i} := by
        apply Subset.antisymm _ (singleton_subset_iff.mpr hs.1.2)
        intro j hj
        by_contra bad
        exact hs.2 ⟨j,mem_inter.mpr ⟨hj,mem_erase.mpr ⟨by simpa using bad,hs.1.1 hj⟩⟩⟩
      simp [eq]
  · change Solve (k+0) _
    apply first k 0 _ ∅ 1 (by decide) (by simp only [card_empty,zero_add]; exact Nat.two_pow_pos k) (by simp)
    · simp
    apply Solve.count 0 (by decide)
    intro s hs
    by_contra bad
    obtain ⟨i,hi⟩ := card_pos.mp (Nat.pos_of_ne_zero bad)
    exact hs.1.2 ⟨i,mem_inter.mpr ⟨hi,hs.1.1 hi⟩⟩

theorem exactFamily (k : ℕ) (U : W) (h : U.card+1 = 2^(k+3)) :
    Solve (2*k+6) (All U) ∧ ¬ Solve (2*k+5) (All U) := by
  rw [show 2*k+6 = (k+3)+(k+3) by omega]
  exact ⟨upper _ U h.le,fun w => (lower k U w).ne h⟩
#print axioms exactFamily
