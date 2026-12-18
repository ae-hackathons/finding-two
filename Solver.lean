import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
open Finset
namespace Audit
abbrev W := Finset ℕ
-- p s k says world s remains possible with at least k errors left.
abbrev State := W → ℕ → Prop
def reply (s q : W) : Bool := decide (s ∩ q).Nonempty
def update (p : State) (q : W) (y : Bool) : State :=
  fun s k => p s (if reply s q = y then k else k+1)
def initial (U : W) (t : ℕ) : State := fun s k => s ⊆ U ∧ k ≤ t
inductive Tree (U : W) (g : ℕ) : ℕ → State → Prop
| name {p : State} (A : W) (size : A.card = g) (ok : ∀ s, p s 0 → A ⊆ s) : Tree U g 0 p
| count {p : State} (r : ℕ) (lt : r < g) (ok : ∀ s, p s 0 → s.card = r) : Tree U g 0 p
| ask {d : ℕ} {p : State} (q : W) (sub : q ⊆ U)
    (yes : Tree U g d (update p q true)) (no : Tree U g d (update p q false)) :
    Tree U g (d+1) p

-- A box represents every subset of top meeting all positive clauses.
structure Box where
  top : W
  clauses : List W
  left : ℕ
def sat (b : Box) (s : W) : Prop := s ⊆ b.top ∧ ∀ a ∈ b.clauses, (s ∩ a).Nonempty
instance (b : Box) (s : W) : Decidable (sat b s) := by unfold sat; infer_instance
def meaning (L : List Box) : State := fun s k => ∃ b ∈ L, sat b s ∧ k ≤ b.left
def narrow (b : Box) (q : W) (y : Bool) : Box :=
  if y then { b with clauses := q :: b.clauses } else {b with top := b.top \ q}
def branch (b : Box) (q : W) (y : Bool) : List Box :=
  narrow b q y :: (if b.left = 0 then [] else [narrow {b with left := b.left-1} q (!y)])
def step (L : List Box) (q : W) (y : Bool) := L.flatMap fun b => branch b q y

lemma narrow_ok (b : Box) (s q : W) (y : Bool) :
    sat (narrow b q y) s ↔ sat b s ∧ reply s q = y := by
  cases y
  · simp only [narrow,Bool.false_eq_true,↓reduceIte,sat,reply,decide_eq_false_iff_not]
    constructor
    · rintro ⟨m,h⟩
      exact ⟨⟨m.trans sdiff_subset,h⟩,fun ⟨i,hi⟩ =>
        (mem_sdiff.mp (m (mem_inter.mp hi).1)).2 (mem_inter.mp hi).2⟩
    rintro ⟨⟨m,h⟩,n⟩
    exact ⟨fun i hi => mem_sdiff.mpr ⟨m hi,fun e => n ⟨i,mem_inter.mpr ⟨hi,e⟩⟩⟩,h⟩
  · simp [sat,narrow,reply,and_assoc,and_left_comm,and_comm]
lemma remains (b : Box) (q : W) (y : Bool) : (narrow b q y).left = b.left := by
  cases y <;> rfl
lemma step_ok (L : List Box) (q : W) (y : Bool) :
    meaning (step L q y) = update (meaning L) q y := by
  funext s k
  apply propext
  simp only [meaning,update,step,List.mem_flatMap]
  constructor
  · rintro ⟨c,⟨b,m,h⟩,u,v⟩
    refine ⟨b,m,?_⟩
    simp only [branch,List.mem_cons] at h
    rcases h with rfl|h
    · rw [narrow_ok] at u
      rw [remains] at v
      exact ⟨u.1,by simpa [u.2]⟩
    split at h
    · simp at h
    simp only [List.mem_singleton] at h
    subst c
    rw [narrow_ok] at u
    rw [remains] at v
    exact ⟨u.1,by simp only at v; split <;> omega⟩
  rintro ⟨b,m,u,v⟩
  split at v
  · rename_i e
    exact ⟨_,⟨b,m,by exact List.mem_cons_self⟩,(narrow_ok b s q y).mpr ⟨u,e⟩,by rwa [remains]⟩
  rename_i e
  let c := {b with left := b.left-1}
  refine ⟨narrow c q (!y),⟨b,m,by simp [branch,show b.left ≠ 0 by omega,c]⟩,
    (narrow_ok _ _ _ _).mpr ⟨u,by cases y <;> simp_all⟩,?_⟩
  rw [remains]; unfold c; simp; omega

lemma up {b : Box} {s u : W} (h : sat b s) (a : s ⊆ u) (c : u ⊆ b.top) : sat b u :=
  ⟨c,fun q hq => (h.2 q hq).mono (inter_subset_inter a (Subset.refl _))⟩
def forced (b : Box) (i : ℕ) := i ∈ b.top ∧ ¬sat b (b.top.erase i)
instance (b : Box) (i : ℕ) : Decidable (forced b i) := by unfold forced; infer_instance
lemma must (b : Box) (i : ℕ) :
    (sat b b.top → forced b i) ↔ ∀ s, sat b s → i ∈ s := by
  constructor
  · intro h s hs
    by_contra bad
    exact (h (up hs hs.1 (Subset.refl _))).2
      (up hs (subset_erase.mpr ⟨hs.1,bad⟩) (erase_subset _ _))
  intro h hb
  exact ⟨h _ hb,fun e => not_mem_erase _ _ (h _ e)⟩

def uniqueSize (b : Box) (r : ℕ) :=
  sat b b.top → b.top.card = r ∧ ∀ i ∈ b.top, forced b i
instance (b : Box) (r : ℕ) : Decidable (uniqueSize b r) := by unfold uniqueSize; infer_instance
lemma size_ok (b : Box) (r : ℕ) :
    uniqueSize b r ↔ ∀ s, sat b s → s.card = r := by
  constructor
  · intro h s hs
    have hb := up hs hs.1 (Subset.refl _)
    have eq : b.top = s := Subset.antisymm (fun i hi =>
      (must b i).mp (fun h' => (h h').2 i hi) s hs) hs.1
    exact eq ▸ (h hb).1
  intro h hb
  refine ⟨h _ hb,fun i hi => ⟨hi,fun z => ?_⟩⟩
  have e := h _ z
  rw [card_erase_of_mem hi] at e
  have := h _ hb
  have := card_pos.mpr (show b.top.Nonempty from ⟨i,hi⟩)
  omega

def fixed (U : W) (L : List Box) :=
  U.filter fun i => ∀ b ∈ L, sat b b.top → forced b i
def finish (U : W) (g : ℕ) (L : List Box) : Bool :=
  decide (g ≤ (fixed U L).card ∨ ∃ r ∈ range g, ∀ b ∈ L, uniqueSize b r)

lemma fixed_ok (U : W) (L : List Box) (i : ℕ) :
    i ∈ fixed U L ↔ i ∈ U ∧ ∀ s, meaning L s 0 → i ∈ s := by
  simp only [fixed,mem_filter,must,meaning,Nat.zero_le,and_true]
  aesop

def Bounded (U : W) (p : State) := ∀ s k, p s k → s ⊆ U
lemma finish_ok (U : W) (g : ℕ) (L : List Box) (h : Bounded U (meaning L)) :
    finish U g L = true ↔ Tree U g 0 (meaning L) := by
  simp only [finish,decide_eq_true_eq,mem_range,size_ok]
  constructor
  · rintro (many|⟨r,lt,ok⟩)
    · obtain ⟨A,sub,c⟩ := exists_subset_card_eq many
      exact .name A c fun s hs i hi => ((fixed_ok U L i).mp (sub hi)).2 s hs
    exact .count r lt fun s ⟨b,m,t,_⟩ => ok b m s t
  intro w
  cases w with
  | count r lt ok => exact Or.inr ⟨r,lt,fun b m s t => ok s ⟨b,m,t,Nat.zero_le _⟩⟩
  | name A size ok =>
    by_cases good : ∃ s, meaning L s 0
    · obtain ⟨s,hs⟩ := good
      rw [← size]
      exact Or.inl (card_le_card (show A ⊆ fixed U L from fun i hi =>
        (fixed_ok U L i).mpr ⟨h s 0 hs (ok s hs hi),fun u hu => ok u hu hi⟩))
    by_cases z : g = 0
    · exact Or.inl (by omega)
    exact Or.inr ⟨0,by omega,fun b m s t => False.elim (good ⟨s,b,m,t,Nat.zero_le _⟩)⟩

def check (U : W) (g : ℕ) : ℕ → List Box → Bool
  | 0,L => finish U g L
  | d+1,L => decide (∃ q ∈ U.powerset,
      check U g d (step L q true) = true ∧ check U g d (step L q false) = true)

theorem check_ok (U : W) (g d : ℕ) (L : List Box) (h : Bounded U (meaning L)) :
    check U g d L = true ↔ Tree U g d (meaning L) := by
  induction d generalizing L with
  | zero => exact finish_ok U g L h
  | succ d ih =>
    have b (q : W) (y : Bool) : Bounded U (meaning (step L q y)) := by
      rw [step_ok]; exact fun s k e => h s _ e
    simp only [check,decide_eq_true_eq,mem_powerset,ih _ (b _ _),step_ok]
    constructor
    · rintro ⟨q,m,a,c⟩; exact .ask q m a c
    intro w; cases w with
    | ask q m a c => exact ⟨q,m,a,c⟩

def possible (p r : State) := ∀ s k, p s k → ∃ j, k ≤ j ∧ r s j
lemma subStep (p : State) (q : W) (y : Bool) : possible (update p q y) p := by
  intro s k h
  exact ⟨_,by unfold update at h; exact (show k ≤ if reply s q = y then k else k+1 by split <;> omega),h⟩

lemma transP {p r t : State} (a : possible p r) (b : possible r t) : possible p t := by
  intro s k h
  obtain ⟨j,e,f⟩ := a s k h
  obtain ⟨i,u,v⟩ := b s j f
  exact ⟨i,e.trans u,v⟩

lemma repeatTest (U q : W) (hq : q ⊆ U) (g d m : ℕ) (p : State) (i j : ℕ)
    (bound : i+j ≤ m+1 ∨ i=0 ∨ j=0)
    (cap : ∀ s k, p s k → k < if reply s q then i else j)
    (cont : ∀ r, possible r p → (∀ s k t l, r s k → r t l → reply s q = reply t q) →
      Tree U g d r) : Tree U g (d+m) p := by
  induction m generalizing p i j with
  | zero =>
    apply cont _ (fun s k h => ⟨k,le_rfl,h⟩)
    intro s k t l hs ht
    have a := cap s k hs
    have b := cap t l ht
    cases e : reply s q <;> cases f : reply t q <;> simp [e,f] at * <;> omega
  | succ m ih =>
    apply Tree.ask q hq
    · apply ih _ i (j-1) (by omega) _ (fun r h => cont r (transP h (subStep _ _ _)))
      intro s k e
      unfold update at e
      have a := cap s _ e
      cases b : reply s q <;> simp [b] at a ⊢ <;> try omega
    · apply ih _ (i-1) j (by omega) _ (fun r h => cont r (transP h (subStep _ _ _)))
      intro s k e
      unfold update at e
      have a := cap s _ e
      cases b : reply s q <;> simp [b] at a ⊢ <;> try omega

lemma brute (U : W) (g t : ℕ) (V : W) (sub : V ⊆ U) (p : State)
    (bound : ∀ s k, p s k → s ⊆ U ∧ k ≤ t)
    (known : ∀ s k a l, p s k → p a l → ∀ i ∉ V, i ∈ s ↔ i ∈ a) :
    Tree U g (V.card*(2*t+1)) p := by
  classical
  induction V using Finset.induction_on generalizing p with
  | empty =>
    simp only [card_empty,Nat.zero_mul]
    by_cases live : ∃ s, p s 0
    · obtain ⟨s,hs⟩ := live
      have same (a : W) (ha : p a 0) : s = a := Finset.ext fun i => known s 0 a 0 hs ha i (by simp)
      by_cases large : g ≤ s.card
      · obtain ⟨A,m,c⟩ := exists_subset_card_eq large
        exact .name A c fun a ha => (same a ha) ▸ m
      exact .count s.card (by omega) fun a ha => congrArg Finset.card (same a ha).symm
    by_cases z : g = 0
    · exact .name ∅ (by simp [z]) fun s _ => empty_subset s
    exact .count 0 (by omega) fun s hs => False.elim (live ⟨s,hs⟩)
  | @insert i V hi ih =>
    rw [card_insert_of_not_mem hi,Nat.succ_mul]
    obtain ⟨m,b⟩ := insert_subset_iff.mp sub
    apply repeatTest U {i} (singleton_subset_iff.mpr m) _ _ _ _ (t+1) (t+1) (by omega)
    · intro s k h; have := (bound s k h).2; simp; omega
    intro r h yes
    apply ih b r
    · intro s k e
      obtain ⟨j,v,w⟩ := h s k e
      exact ⟨(bound s j w).1,v.trans (bound s j w).2⟩
    intro s k a l hs ha j hj
    by_cases eq : j = i
    · subst j
      have y := Bool.eq_iff_iff.mp (yes _ _ _ _ hs ha)
      simpa [reply,Finset.Nonempty] using y
    obtain ⟨u,_,e⟩ := h s k hs
    obtain ⟨v,_,f⟩ := h a l ha
    exact known s u a v e f j (by simp [hj,eq])

def start (U : W) (t : ℕ) : List Box := [⟨U,[],t⟩]
lemma root (U : W) (t : ℕ) : meaning (start U t) = initial U t := by
  funext s k; simp [meaning,start,initial,sat]
theorem answer (U : W) (g t d : ℕ) :
    check U g d (start U t) = true ↔ Tree U g d (initial U t) := by
  rw [check_ok,root]; rw [root]; exact fun s k e => e.1

theorem finite (U : W) (g t : ℕ) :
    check U g (U.card*(2*t+1)) (start U t) = true := by
  rw [answer]
  apply brute U g t U (Subset.refl _) _ (fun _ _ h => h)
  intro s k a l hs ha i hi
  exact iff_of_false (fun e => hi (hs.1 e)) (fun e => hi (ha.1 e))
#print axioms answer
#print axioms finite

def feasible (U : W) (g t : ℕ) :=
  (range (U.card*(2*t+1)+1)).filter fun d => check U g d (start U t)
lemma member (U : W) (g t : ℕ) : U.card*(2*t+1) ∈ feasible U g t :=
  mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_self _),finite U g t⟩
def optimum (U : W) (g t : ℕ) :=
  (feasible U g t).min' ⟨_,member U g t⟩
theorem exactCost (U : W) (g t : ℕ) :
    Tree U g (optimum U g t) (initial U t) ∧
    ∀ d, Tree U g d (initial U t) → optimum U g t ≤ d := by
  constructor
  · have mem : optimum U g t ∈ feasible U g t := min'_mem _ _
    exact (answer _ _ _ _).mp (mem_filter.mp mem).2
  intro d w
  by_cases h : d ≤ U.card*(2*t+1)
  · exact min'_le _ _ (mem_filter.mpr ⟨mem_range.mpr (by omega),(answer _ _ _ _).mpr w⟩)
  exact le_trans (min'_le _ _ (member U g t)) (by omega)
#print axioms exactCost
