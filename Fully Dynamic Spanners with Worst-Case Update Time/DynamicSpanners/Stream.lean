import DynamicSpanners.Sampling

namespace DynamicSpanners
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] [Fintype V]

def draws (n x d : ℕ) := x * block n d
def seed (x : ℕ) (xs : List V) (d : ℕ) := sample (draws (Fintype.card V) x d) xs

noncomputable def bad (T : Finset (List V)) (P : List V → Prop) := T.filter fun xs => ¬ P xs

def Reliable (V : Type*) [LinearOrder V] [Fintype V] (x a : ℕ) (P : List V → Prop) : Prop :=
  let T := tapes V (x * (Fintype.card V + 1))
  2^x * (bad T P).card ≤ a * T.card

variable {x a b : ℕ} {P Q : List V → Prop}

theorem Reliable.weaken (h : Reliable V x a P) (f : ∀ xs, P xs → Q xs) :
    Reliable V x a Q := by
  apply le_trans _ h
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro xs e
  exact mem_filter.mpr ⟨(mem_filter.mp e).1,fun p => (mem_filter.mp e).2 (f xs p)⟩

theorem Reliable.both (p : Reliable V x a P) (q : Reliable V x b Q) :
    Reliable V x (a+b) (fun xs => P xs ∧ Q xs) := by
  let T := tapes V (x * (Fintype.card V + 1))
  have sub : bad T (fun xs => P xs ∧ Q xs) ⊆
      (bad T P) ∪ (bad T Q) := by
    intro xs e
    simp only [bad,mem_filter,mem_union] at e ⊢
    grind
  unfold Reliable
  dsimp only
  apply (Nat.mul_le_mul_left _ ((card_le_card sub).trans (card_union_le ..))).trans
  rw [Nat.mul_add,Nat.add_mul]
  exact Nat.add_le_add p q

theorem reliable_true (x : ℕ) : Reliable V x 0 (fun _ => True) := by simp [bad,Reliable]

theorem reliable_all {I : Type*} (s : Finset I) (R : I → List V → Prop)
    (h : ∀ i, Reliable V x a (R i)) :
    Reliable V x (s.card * a) (fun xs => ∀ i ∈ s, R i xs) := by
  induction s using Finset.induction_on with
  | empty => simp [bad,Reliable]
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi,Nat.succ_mul]
    exact (ih.both (h i)).weaken fun xs e => by simp [e.2]; exact e.1

theorem reliable_graph (g : Graph V) (x d : ℕ) :
    Reliable V x (Fintype.card V) (fun xs => Hits g (seed x xs d) d) := by
  let R := fun u (xs : List V) => d < (nbr g u).card →
    (nbr g u ∩ seed x xs d).Nonempty
  have h (u : V) : Reliable V x 1 (R u) := by
    by_cases big : d < (nbr g u).card
    · let t := x * (Fintype.card V + 1)
      have len : draws (Fintype.card V) x d ≤ t :=
        Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.div_le_self ..))
      have sub : bad (tapes V t) (R u) ⊆
          misses (nbr g u) (draws (Fintype.card V) x d) t := by
        intro xs e
        have memBad (P : List V → Prop) (h : xs ∈ bad (tapes V t) P) : xs ∈ tapes V t ∧ ¬P xs := mem_filter.mp h
        obtain ⟨a,b⟩ := memBad _ e
        exact mem_filter.mpr ⟨a,disjoint_left.mpr fun v hv hu =>
          b (fun _ => ⟨v,mem_inter.mpr ⟨hu,hv⟩⟩)⟩
      unfold Reliable
      dsimp only
      rw [Nat.one_mul]
      exact (Nat.mul_le_mul_left _ (card_le_card sub)).trans (miss_rate _ d x t big len)
    · simp [bad,Reliable,R,big]
  have z := reliable_all univ R h
  rw [card_univ,Nat.mul_one] at z
  exact z.weaken fun _ e u => e u (mem_univ _)

theorem reliable_groups (gs : List (Graph V)) (x d : ℕ) :
    Reliable V x (gs.length * Fintype.card V) (fun xs => ∀ g ∈ gs, Hits g (seed x xs d) d) := by
  induction gs with
  | nil => simp [bad,Reliable]
  | cons g gs ih =>
    rw [List.length_cons,Nat.succ_mul]
    exact (ih.both (reliable_graph g x d)).weaken fun xs e h hh => by
      rcases List.mem_cons.mp hh with rfl | m
      · exact e.2
      · exact e.1 h m

namespace Plan

def views : Plan → ℕ
  | base _ => 1
  | layer _ t _ r => t + r.views

theorem reliable_plan {p : Plan} {q : State V p} (v : p.Valid q) (x : ℕ) :
    Reliable V x (p.views * Fintype.card V) (fun xs => p.Good (seed x xs) q) := by
  induction p with
  | base d =>
    rw [views,Nat.one_mul]
    exact reliable_graph q x d
  | layer s t d r ih =>
    obtain ⟨gs,w⟩ := q
    obtain ⟨_,len,h,_⟩ := v
    rw [views,Nat.add_mul,← len]
    exact (reliable_groups gs x d).both (ih h)

theorem budget_mono (m b : Mode) (n : ℕ) (p : Plan) {z z' : ℕ → ℕ}
    (h : ∀ i, z i ≤ z' i) : p.budget m b n z ≤ p.budget m b n z' := by
  have c (a : Mode) (d : ℕ) : a.cost n (z d) ≤ a.cost n (z' d) := by
    cases a
    · exact Nat.add_le_add_left (Nat.mul_le_mul_right n (h d)) n
    · exact Nat.add_le_add_left (Nat.mul_le_mul (h d) (h d)) n
  induction p with
  | base d => exact Nat.add_le_add_right (c b d) _
  | layer s t d r ih => exact Nat.add_le_add (Nat.mul_le_mul_left t (c m d)) ih

/-- A fixed sequence of post-update snapshots. The deterministic update does not see the seed. -/
def Success (m b : Mode) (x : ℕ) (xs : List V) (p : Plan) (q : State V p) :
    List (Graph V) → Prop
  | [] => True
  | g :: gs =>
    let w := p.update q g
    p.Valid w ∧ p.input w = g ∧ p.traffic q w ≤ p.factor * edits (p.input q) g ∧
    Spanner m.k g (p.output m b (seed x xs) w) ∧
    (p.output m b (seed x xs) w).card ≤
      p.budget m b (Fintype.card V) (draws (Fintype.card V) x) ∧
    Success m b x xs p w gs

theorem reliable_run {p : Plan} {q : State V p} (m b : Mode) (mb : b.k ≤ m.k)
    (fit : p.Fits (Fintype.card V)) (v : p.Valid q) (x : ℕ) (gs : List (Graph V)) :
    Reliable V x (gs.length * (p.views * Fintype.card V))
      (fun xs => Success m b x xs p q gs) := by
  induction gs generalizing q with
  | nil => simp [bad,Reliable,Success]
  | cons g gs ih =>
    have valid := (advance fit v g (fun _ => card_le_univ _)).1
    rw [List.length_cons,Nat.succ_mul]
    apply ((ih valid).both (reliable_plan valid x)).weaken
    intro xs h
    obtain ⟨a,e,t,s,z⟩ := dynamic fit v g m b mb h.2
    exact ⟨a,e,t,s,z.trans (budget_mono m b _ p fun _ => sample_size _ xs),h.1⟩

theorem high_probability {p : Plan} (m b : Mode) (mb : b.k ≤ m.k)
    (fit : p.Fits (Fintype.card V)) (x a : ℕ) (gs : List (Graph V))
    (accuracy : Fintype.card V ^ a * (gs.length * (p.views * Fintype.card V)) ≤ 2^x) :
    let T := tapes V (x * (Fintype.card V + 1))
    Fintype.card V ^ a * (bad T fun xs => Success m b x xs p p.start gs).card ≤ T.card := by
  have h := reliable_run m b mb fit (initial (V := V) p).1 x gs
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^x from Nat.pow_pos (by decide))
  rw [← Nat.mul_assoc, Nat.mul_comm (2^x), Nat.mul_assoc]
  exact (Nat.mul_le_mul_left _ h).trans (by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ accuracy)

end Plan
end DynamicSpanners
