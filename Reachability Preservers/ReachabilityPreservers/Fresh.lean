import ReachabilityPreservers.RoundLP
namespace ReachabilityPreservers.Rounding
open Finset
variable {α β : Type*}

open scoped Classical
noncomputable def losses (p : α → Prop) (s : Multiset α) :=
  (s.filter (fun a => ¬p a)).card

theorem push {p : α → Prop} {q : β → Prop} (f : α → β) (s : Multiset α)
    (h : ∀ a, p a → q (f a)) : losses q (s.map f) ≤ losses p s := by
  classical
  rw [losses,losses,Multiset.filter_map,Multiset.card_map]
  exact Multiset.card_le_card (Multiset.monotone_filter_right _ (fun a m b => m (h a b)))

theorem losses_le (p : α → Prop) (s : Multiset α) : losses p s ≤ s.card :=
  Multiset.card_le_card (Multiset.filter_le _ _)

theorem no_loss (p : α → Prop) {a : α} (h : p a) (n : ℕ) :
    losses p (Multiset.replicate n a) = 0 := by
  apply Multiset.card_eq_zero.mpr
  apply Multiset.filter_eq_nil.mpr
  intro b m
  rwa [(Multiset.mem_replicate.mp m).2,not_not]

theorem volume (s : Multiset α) (t : α → Multiset β) (u : ℕ)
    (h : ∀ a, (t a).card = u) : (s.bind t).card = s.card*u := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.cons_bind,Multiset.card_add,h,ih,Multiset.card_cons,Nat.succ_mul,add_comm]

theorem mix (s : Multiset α) (t : α → Multiset β) (p : α → Prop) (q : β → Prop)
    (u f z : ℕ) (size : ∀ a, (t a).card = u)
    (safe : ∀ a, p a → z*losses q (t a) ≤ f*u) :
    z*losses q (s.bind t) ≤ z*losses p s*u+s.card*(f*u) := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp [losses]
  | cons a s ih =>
    have split : losses q ((a ::ₘ s).bind t) = losses q (t a)+losses q (s.bind t) := by
      rw [Multiset.cons_bind,losses,Multiset.filter_add,Multiset.card_add]; rfl
    rw [split,mul_add,Multiset.card_cons,Nat.succ_mul]
    by_cases h : p a
    · have eq : losses p (a ::ₘ s) = losses p s := by
        rw [losses,Multiset.filter_cons_of_neg (p := fun b => ¬p b) s (not_not.mpr h)]; rfl
      rw [eq]
      have := safe a h
      omega
    have eq : losses p (a ::ₘ s) = losses p s+1 := by
      rw [losses,Multiset.filter_cons_of_pos (p := fun b => ¬p b) s h,Multiset.card_cons]; rfl
    rw [eq,mul_add,mul_one,add_mul]
    have := Nat.mul_le_mul_left z ((losses_le q (t a)).trans (size a).le)
    omega

/-- Equal-mass extension of a finite law for the analysis of adaptive calls. -/
def copies (n : ℕ) (s : Multiset α) := s.bind fun a => Multiset.replicate n a

theorem copies_size (n : ℕ) (s : Multiset α) : (copies n s).card = s.card*n :=
  volume s _ _ fun _ => Multiset.card_replicate _ _

theorem copies_bound (n z : ℕ) (p : α → Prop) (s : Multiset α) (h : z*losses p s ≤ s.card) :
    z*losses p (copies n s) ≤ (copies n s).card := by
  rw [copies_size]
  have t := mix s (fun a => Multiset.replicate n a) p p n 0 z
    (fun _ => Multiset.card_replicate _ _) (fun a b => by rw [no_loss p b]; simp)
  rw [zero_mul,mul_zero,add_zero] at t
  exact t.trans (Nat.mul_le_mul_right _ h)

variable {V : Type*} [LinearOrder V] [Fintype V]

abbrev Offers (V : Type*) := Graph V → Multiset (Graph V)

def common (L : Offers V) := ∏ Q : Graph V, (L Q).card

def other (L : Offers V) (Q : Graph V) := ∏ R ∈ univ.erase Q, (L R).card

def flat (L : Offers V) (Q : Graph V) := copies (other L Q) (L Q)

theorem flat_size (L : Offers V) (Q : Graph V) : (flat L Q).card = common L := by
  rw [flat,copies_size]
  exact mul_prod_erase _ (fun R => (L R).card) (mem_univ Q)

omit [LinearOrder V] in
theorem common_pos {L : Offers V} (h : ∀ Q, 0 < (L Q).card) : 0 < common L :=
  prod_pos fun Q _ => h Q
end ReachabilityPreservers.Rounding
