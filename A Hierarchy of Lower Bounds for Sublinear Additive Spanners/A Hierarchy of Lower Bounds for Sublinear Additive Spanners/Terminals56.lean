import Detour43
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
set_option autoImplicit false
open scoped Classical
open Fintype Finset
namespace Terminals56
noncomputable section
variable {V : Type} [Fintype V]

local instance permFinite : Fintype (Equiv.Perm V) :=
  Fintype.ofInjective (fun π : Equiv.Perm V => (π : V → V)) (fun _ _ e =>
    Equiv.ext (congrFun e))

variable {X A Y B : Finset V}

def hit (X A : Finset V) (p : Equiv.Perm V) : Prop :=
  ∃ i ∈ X, p i ∈ A

def move (p : Equiv.Perm V) (i a : V) := p.trans (Equiv.swap (p i) a)

omit [Fintype V] in
theorem moved (p : Equiv.Perm V) (i a : V) : move p i a i = a :=
  Equiv.swap_apply_left _ _

omit [Fintype V] in
theorem only (p : Equiv.Perm V) (h : ¬hit X A p)
    {i a j : V} (hi : i ∈ X) (hj : j ∈ X) (e : move p i a j ∈ A) : j = i := by
  by_cases g : j = i
  · exact g
  have w : p j ∉ A := fun u => h ⟨j,hj,u⟩
  change Equiv.swap (p i) a (p j) ∈ A at e
  rw [Equiv.swap_apply_def, ite_eq_right (fun r => g (p.injective r))] at e
  split at e
  · exact False.elim (h ⟨i,hi,e⟩)
  · exact False.elim (w e)

omit [Fintype V] in
theorem inverse (p : Equiv.Perm V) (i a : V) :
    (move p i a).trans (Equiv.swap (p i) a) = p := by
  apply Equiv.ext
  intro x
  exact congrArg (fun e : Equiv.Perm V => e (p x)) (Equiv.swap_swap (p i) a)

def count (P : Equiv.Perm V → Prop) := (univ.filter P).card

/-- Exchange a position with a witness. The new hit has a unique
position, so only the old occupant has to be recorded. -/
theorem one (P : Equiv.Perm V → Prop) (C : ℕ) (hn : 0 < Fintype.card V)
    (size : Fintype.card V ≤ C*(X.card*A.card))
    (keep : ∀ p, P p → ∀ i ∈ X, ∀ a ∈ A, P (move p i a)) :
    count P ≤ (C+1)*count (fun p => P p ∧ hit X A p) := by
  let M := univ.filter (fun p => P p ∧ ¬hit X A p)
  let H := univ.filter (fun p => P p ∧ hit X A p)
  let f : (↥M × ↥X × ↥A) → (↥H × V) :=
    fun ⟨p,i,a⟩ => (⟨move p.val i.val a.val,mem_filter.mpr ⟨mem_univ _,
      keep p.val (mem_filter.mp p.property).2.1 i.val i.property a.val a.property,
      i.val,i.property,by rw [moved];exact a.property⟩⟩,p.val i.val)
  have inj : Function.Injective f := by
    rintro ⟨p,i,a⟩ ⟨q,j,b⟩ e
    have t : move p.val i.val a.val = move q.val j.val b.val :=
      congrArg (fun x => x.1.val) e
    have u : p.val i.val = q.val j.val := congrArg Prod.snd e
    have z : j = i := Subtype.ext (only p.val (mem_filter.mp p.property).2.2
      i.property j.property (by rw [t,moved];exact b.property))
    subst j
    have eq : a = b := Subtype.ext (by
      have g := DFunLike.congr_fun t i.val
      rwa [moved,moved] at g)
    subst b
    have pi : p = q := Subtype.ext (by
      rw [← inverse p.val i.val a.val, t, u, inverse])
    subst q
    rfl
  have h := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_prod,Fintype.card_coe] at h
  have c : M.card ≤ C*H.card := by
    apply Nat.le_of_mul_le_mul_right _ hn
    calc
      _ ≤ M.card*(C*(X.card*A.card)) := Nat.mul_le_mul_left _ size
      _ = C*(M.card*(X.card*A.card)) := Nat.mul_left_comm _ _ _
      _ ≤ C*(H.card*Fintype.card V) := Nat.mul_le_mul_left _ h
      _ = _ := (Nat.mul_assoc _ _ _).symm
  have g : H.card+M.card = count P := by
    simpa [H,M,count,filter_filter] using
      (Finset.card_filter_add_card_filter_not (s := univ.filter P) (hit X A))
  have eq : count (fun p => P p ∧ hit X A p) = H.card := by
    unfold count
    apply congrArg Finset.card
    ext
    simp [H]
  rw [eq]
  rw [Nat.add_mul,one_mul]
  omega

theorem joint (C D : ℕ) (hn : 0 < Fintype.card V)
    (slots : Disjoint X Y) (spheres : Disjoint A B)
    (s : Fintype.card V ≤ C*(X.card*A.card))
    (t : Fintype.card V ≤ D*(Y.card*B.card)) :
    Fintype.card (Equiv.Perm V) ≤
      ((C+1)*(D+1))*count (fun p => hit X A p ∧ hit Y B p) := by
  have f := one (fun _ => True) C hn s (fun _ _ _ _ _ _ => trivial)
  have k : Fintype.card (Equiv.Perm V) ≤ (C+1)*count (hit X A) := by
    simpa [count] using f
  have h := one (hit X A) D hn t (by
    rintro p ⟨j,hj,a⟩ i hi b hb
    have neq : p j ≠ p i := fun e => Finset.disjoint_left.mp slots hj (p.injective e ▸ hi)
    have ne : p j ≠ b := fun e => Finset.disjoint_left.mp spheres a (e.symm ▸ hb)
    refine ⟨j,hj,?_⟩
    change Equiv.swap (p i) b (p j) ∈ A
    simpa [Equiv.swap_apply_def,neq,ne] using a)
  rw [Nat.mul_assoc]
  exact k.trans (Nat.mul_le_mul_left _ h)

theorem choose_sets {E : Type} [Fintype E] (L R : E → Finset V)
    (C D : ℕ) (hn : 0 < Fintype.card V) (slots : Disjoint X Y)
    (opp : ∀ e, Disjoint (L e) (R e))
    (s : ∀ e, Fintype.card V ≤ C*(X.card*(L e).card))
    (t : ∀ e, Fintype.card V ≤ D*(Y.card*(R e).card)) :
    ∃ S T : Finset V, S.card = X.card ∧ T.card = Y.card ∧ Disjoint S T ∧
      Fintype.card E ≤ ((C+1)*(D+1)) *
        (univ.filter fun e => (∃ x ∈ S, x ∈ L e) ∧ (∃ y ∈ T, y ∈ R e)).card := by
  let hit2 (p : Equiv.Perm V) (e : E) := hit X (L e) p ∧ hit Y (R e) p
  let price := (C+1)*(D+1)
  have a : (∑ _ : Equiv.Perm V, Fintype.card E) ≤
      ∑ p : Equiv.Perm V, price * (univ.filter (hit2 p)).card := by
    have u : (∑ _ : E, Fintype.card (Equiv.Perm V)) ≤
        ∑ e : E, price * count (fun p => hit2 p e) :=
      sum_le_sum fun e _ => joint C D hn slots (opp e) (s e) (t e)
    simp only [count,Finset.card_filter,← Finset.mul_sum] at u ⊢
    rw [Finset.sum_comm] at u
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm] at u ⊢
    apply u.trans
    apply Nat.mul_le_mul_left
    apply Finset.sum_le_sum
    intro q _
    apply Finset.sum_le_sum
    intro e _
    by_cases h : hit2 q e <;> simp only [h, ite_true, ite_false, le_refl]
  obtain ⟨p,hp⟩ : ∃ p : Equiv.Perm V, Fintype.card E ≤
      price * (univ.filter (hit2 p)).card := by
    by_contra! bad
    exact a.not_gt (Finset.sum_lt_sum_of_nonempty univ_nonempty fun p _ => bad p)
  refine ⟨X.image p,Y.image p,card_image_of_injective _ p.injective,
    card_image_of_injective _ p.injective,?_,?_⟩
  · rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,e⟩ := mem_image.mp hy
    exact Finset.disjoint_left.mp slots hi (p.injective e ▸ hj)
  · apply hp.trans
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro e he
    obtain ⟨⟨i,hi,u⟩,⟨j,hj,v⟩⟩ := (mem_filter.mp he).2
    exact mem_filter.mpr ⟨mem_univ _,⟨_,mem_image_of_mem p hi,u⟩,⟨_,mem_image_of_mem p hj,v⟩⟩
end
end Terminals56
