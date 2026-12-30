import Hierarchy.Size
set_option autoImplicit false
namespace Hierarchy.Upper.Promote
open scoped Classical
open Finset
noncomputable section
variable {V : Type} {p : ℝ} {A B : Finset V} {x : V}

def mass (A : Finset V) (p : ℝ) (B : Finset V) : ℝ :=
  p^B.card * (1-p)^(A.card-B.card)

def avg (A : Finset V) (p : ℝ) (f : Finset V → ℝ) :=
  ∑ B ∈ A.powerset, mass A p B * f B

theorem pos (h : 0 ≤ p) (k : p ≤ 1) (A B : Finset V) : 0 ≤ mass A p B :=
  mul_nonneg (pow_nonneg h _) (pow_nonneg (sub_nonneg.mpr k) _)

theorem total (A : Finset V) (p : ℝ) : ∑ B ∈ A.powerset, mass A p B = 1 := by
  unfold mass
  rw [sum_pow_mul_eq_add_pow,show p+(1-p)=1 by ring,one_pow]

theorem mono (h : 0 ≤ p) (k : p ≤ 1) {f g : Finset V → ℝ}
    (l : ∀ B ⊆ A, f B ≤ g B) : avg A p f ≤ avg A p g :=
  sum_le_sum fun _ b => mul_le_mul_of_nonneg_left (l _ (mem_powerset.mp b)) (pos h k _ _)

theorem const (A : Finset V) (p a : ℝ) : avg A p (fun _ => a) = a := by
  rw [avg,← sum_mul,total,one_mul]

theorem add (A : Finset V) (p : ℝ) (f g : Finset V → ℝ) :
    avg A p (fun B => f B + g B) = avg A p f + avg A p g := by
  simp only [avg,mul_add,sum_add_distrib]

theorem scale (A : Finset V) (p a : ℝ) (f : Finset V → ℝ) :
    avg A p (fun B => a*f B) = a * avg A p f := by
  simp only [avg,mul_sum,mul_left_comm a]

/-- Factor out any single coin. This also certifies the independence interpretation
of the weights, including the degenerate rates zero and one. -/
theorem step (hx : x ∉ A) (p : ℝ) (f : Finset V → ℝ) :
    avg (insert x A) p f = (1-p)*avg A p f + p*avg A p (fun B => f (insert x B)) := by
  have miss (B) (h : B ∈ A.powerset) : x ∉ B := fun e => hx (mem_powerset.mp h e)
  have hd : Disjoint A.powerset (A.powerset.image (insert x)) := by
    rw [disjoint_left]
    intro B b g
    obtain ⟨T,_,rfl⟩ := mem_image.mp g
    exact miss _ b (mem_insert_self _ _)
  have inj : Set.InjOn (insert x) (A.powerset : Set (Finset V)) := by
    intro U hu W hw e
    simpa [erase_insert (miss U hu),erase_insert (miss W hw)] using
      congrArg (fun t : Finset V => t.erase x) e
  unfold avg
  rw [powerset_insert,sum_union hd,sum_image inj,mul_sum,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro B b
    have := card_le_card (mem_powerset.mp b)
    rw [mass,mass,card_insert_of_notMem hx,show A.card+1-B.card=A.card-B.card+1 by omega,pow_succ]
    ring
  · apply sum_congr rfl
    intro B b
    rw [mass,mass,card_insert_of_notMem hx,card_insert_of_notMem (miss _ b),Nat.add_sub_add_right,pow_succ]
    ring

theorem mean (A : Finset V) (p : ℝ) :
    avg A p (fun B => (B.card:ℝ)) = (A.card:ℝ)*p := by
  induction A using Finset.induction_on with
  | empty => simp [avg]
  | @insert x A hx ih =>
    rw [step hx,card_insert_of_notMem hx]
    have e : avg A p (fun B => ((insert x B).card:ℝ)) =
        avg A p (fun B => (B.card:ℝ)+1) := by
      apply sum_congr rfl
      intro B b
      dsimp only
      rw [card_insert_of_notMem (show x ∉ B from fun g => hx (mem_powerset.mp b g)),Nat.cast_add,Nat.cast_one]
    rw [e,add A p (fun B => (B.card:ℝ)) (fun _ => 1),const,ih]
    push_cast
    ring

theorem second (A : Finset V) (p : ℝ) :
    avg A p (fun B => (B.card:ℝ)^2) = ((A.card:ℝ)*p)^2 + A.card*p*(1-p) := by
  induction A using Finset.induction_on with
  | empty => simp [avg]
  | @insert x A hx ih =>
    rw [step hx,card_insert_of_notMem hx]
    have e : avg A p (fun B => ((insert x B).card:ℝ)^2) =
        avg A p (fun B => (B.card:ℝ)^2+2*B.card+1) := by
      apply sum_congr rfl
      intro B b
      dsimp only
      rw [card_insert_of_notMem (show x ∉ B from fun g => hx (mem_powerset.mp b g))]
      push_cast
      ring
    rw [e,add A p (fun B => (B.card:ℝ)^2+2*B.card) (fun _ => 1),const,
      add A p (fun B => (B.card:ℝ)^2) (fun B => 2*B.card),scale A p 2 (fun B => (B.card:ℝ)),mean,ih]
    push_cast
    ring
end
end Hierarchy.Upper.Promote
