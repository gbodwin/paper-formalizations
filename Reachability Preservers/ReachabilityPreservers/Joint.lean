import ReachabilityPreservers.Thin
namespace ReachabilityPreservers.Joint
open Finset
variable {α β : Type*}

theorem left (s : Multiset α) (t : Multiset β)
    (p : α × β → Prop) [DecidablePred p] (q : α → Prop) [DecidablePred q]
    (h : ∀ a ∈ s, ∀ b ∈ t, p (a,b) → q a) :
    ((s ×ˢ t).filter p).card ≤ (s.filter q).card*t.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have z := ih fun x m => h x (Multiset.mem_cons_of_mem m)
    rw [Multiset.cons_product,Multiset.filter_add,Multiset.card_add]
    by_cases m : q a
    · rw [Multiset.filter_cons_of_pos _ m,Multiset.card_cons,Nat.succ_mul,add_comm _ t.card]
      apply Nat.add_le_add _ z
      exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans (Multiset.card_map _ _).le
    have u : (t.map fun b => (a,b)).filter p = 0 := by
      apply Multiset.filter_eq_nil.mpr
      intro x hx
      obtain ⟨y,r,rfl⟩ := Multiset.mem_map.mp hx
      exact fun e => m (h a (by simp) y r e)
    rw [u,Multiset.card_zero,zero_add,Multiset.filter_cons_of_neg _ m]
    exact z

theorem right (s : Multiset α) (t : Multiset β)
    (p : α × β → Prop) [DecidablePred p] (q : β → Prop) [DecidablePred q]
    (h : ∀ a ∈ s, ∀ b ∈ t, p (a,b) → q b) :
    ((s ×ˢ t).filter p).card ≤ s.card*(t.filter q).card := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons b t ih =>
    have z := ih fun x m y r => h x m y (Multiset.mem_cons_of_mem r)
    rw [Multiset.product_cons,Multiset.filter_add,Multiset.card_add]
    by_cases m : q b
    · rw [Multiset.filter_cons_of_pos _ m,Multiset.card_cons,Nat.mul_succ,add_comm _ s.card]
      apply Nat.add_le_add _ z
      exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans (Multiset.card_map _ _).le
    have u : (s.map fun a => (a,b)).filter p = 0 := by
      apply Multiset.filter_eq_nil.mpr
      intro x hx
      obtain ⟨y,r,rfl⟩ := Multiset.mem_map.mp hx
      exact fun e => m (h y r b (by simp) e)
    rw [u,Multiset.card_zero,zero_add,Multiset.filter_cons_of_neg _ m]
    exact z

variable {V : Type*} [LinearOrder V] [Fintype V] [Nonempty V] {G P H : Graph V}

def choose (G P : Graph V) (z : Graph V × Graph V) :=
  Search.pick G P (Search.solve G P z.1 z.2) G

theorem feasible (G P : Graph V) (z : Graph V × Graph V) :
    Preserves G (choose G P z) P :=
  (Search.pick_spec _ _ _ _ G.card (.inr ⟨⟨by rfl,fun _ _ => id⟩,le_rfl⟩)).1

def law (G P : Graph V) (c : ℕ) (Z : Multiset (Graph V)) :=
  let k := Search.tuning (Fintype.card V)
  ((Thin.sample G P k c) ×ˢ Z).map (choose G P)

open scoped Classical in
noncomputable def losses (G P : Graph V) (Z : Multiset (Graph V)) (B : ℕ) :=
  (Z.filter (fun J => ¬(Preserves G J P ∧ J.card ≤ B))).card

def budget (n o C c : ℕ) := (max (Thin.factor n c) C + 6 + 8*bits n)*Search.tuning n*o

theorem certified (opt : SteinerOptimal G P H) (A B : Graph V) (C c : ℕ)
    (h : Search.External G P A B H (max (Thin.factor (Fintype.card V) c) C)) :
    (choose G P (A,B)).card ≤ budget (Fintype.card V) H.card C c :=
  (Search.pick_spec G P (Search.solve G P A B) G _ (.inl (Search.solve_spec _ _ _ _ _ _ opt h))).2

open scoped Classical

/-- A successful-output guarantee is needed only in the small regime.
The probability estimate has no union-bound loss across the two regimes. -/
theorem combined (opt : SteinerOptimal G P H) (C c : ℕ) (Z : Multiset (Graph V))
    (pos : 0 < Z.card)
    (small : H.card^7 < Fintype.card V^5 → Fintype.card V^c *
      losses G P Z (C*Search.tuning (Fintype.card V)*H.card) ≤ Z.card) :
    let n := Fintype.card V
    let Y := law G P c Z
    0 < Y.card ∧ (∀ J ∈ Y, Preserves G J P) ∧
    n^c * Thin.overload (budget n H.card C c) Y ≤ Y.card := by
  let n := Fintype.card V
  let k := Search.tuning n
  let S := Thin.sample G P k c
  let U := budget n H.card C c
  let L := (Thin.levels n+1)*Thin.block n k c*H.card
  let p := fun z => U < (choose G P z).card
  obtain ⟨a,t,b⟩ := Thin.lemma_two opt.1 k c
  have y : (law G P c Z).card = S.card * Z.card := by rw [law,Multiset.card_map,Multiset.card_product]
  refine ⟨y.symm ▸ Nat.mul_pos a pos,?_,?_⟩
  · intro J h
    obtain ⟨z,_,rfl⟩ := Multiset.mem_map.mp h
    exact feasible G P z
  change n^c * Thin.overload U (law G P c Z) ≤ (law G P c Z).card
  rw [y,Thin.overload,law,Multiset.filter_map,Multiset.card_map]
  rcases lt_or_ge (H.card^7) (n^5) with lt|ge
  · have q := right S Z p (fun J => ¬ (Preserves G J P ∧ J.card ≤ C*k*H.card)) (by
      intro A _ B _ u valid
      apply u.not_ge
      apply certified opt A B C c
      refine ⟨fun e => (lt.not_ge e).elim, fun _ => ⟨valid.1,valid.2.trans ?_⟩⟩
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right _ _)))
    apply (Nat.mul_le_mul_left _ q).trans
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (small lt)
  · have q := left S Z p (fun A => L < A.card) (by
      intro A ha B _ u
      by_contra! z
      apply u.not_ge
      apply certified opt A B C c
      refine ⟨fun _ => ⟨t A ha,z.trans ?_⟩,fun e => (ge.not_gt e).elim⟩
      apply Nat.mul_le_mul_right
      exact (Thin.scaling (Search.tune Fintype.card_pos).1 n c).trans
        (Nat.mul_le_mul_right _ (le_max_left _ _)))
    apply (Nat.mul_le_mul_left _ q).trans
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ b

def excess (a d c : ℕ) := a + (3*(c+7))^d*(2*d)^(2*d)

theorem ratio {d a C : ℕ} (hd : 0 < d) (ext : C^d ≤ a*Fintype.card V)
    (opt : SteinerOptimal G P H) (c : ℕ) (Z : Multiset (Graph V)) (pos : 0 < Z.card)
    (small : H.card^7 < Fintype.card V^5 → Fintype.card V^c *
      losses G P Z (C*Search.tuning (Fintype.card V)*H.card) ≤ Z.card) :
    let n := Fintype.card V
    let Y := law G P c Z
    0 < Y.card ∧ (∀ J ∈ Y, Preserves G J P) ∧
    n^c * (Y.filter fun J =>
      coefficient d (excess a d c) * n^(4*d+7) * H.card^(7*d) < J.card^(7*d)).card ≤ Y.card := by
  let n := Fintype.card V
  have hn : 0 < n := Fintype.card_pos
  have size : (max (Thin.factor n c) C)^d ≤ excess a d c * n := by
    rw [excess,add_mul]
    rcases le_total (Thin.factor n c) C with h|h
    · rw [max_eq_right h]; exact ext.trans (Nat.le_add_right _ _)
    rw [max_eq_left h]; exact (Thin.factor_bound hd hn c).trans (Nat.le_add_left _ _)
  obtain ⟨m,l,u⟩ := combined opt C c Z pos small
  refine ⟨m,l,?_⟩
  apply le_trans _ u
  apply Nat.mul_le_mul_left
  let Y := law G P c Z
  let p := fun J : Graph V => coefficient d (excess a d c) * n^(4*d+7) * H.card^(7*d) < J.card^(7*d)
  let q := fun J : Graph V => budget n H.card C c < J.card
  have h : ∀ J, p J → q J := by
    intro J j
    exact lt_of_not_ge (fun z => j.not_ge (absorb hn hd (Search.tune hn).2.2 size z))
  have sub (D : Multiset (Graph V)) : (D.filter p).card ≤ (D.filter q).card := by
    induction D using Multiset.induction_on with
    | empty => simp
    | cons J D ih =>
      by_cases e : p J
      · simp [e,h J e,ih]
      by_cases t : q J <;> simp [e,t] <;> omega
  exact sub Y
end ReachabilityPreservers.Joint
