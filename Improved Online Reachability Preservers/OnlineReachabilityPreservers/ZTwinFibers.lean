import OnlineReachabilityPreservers.ZTwinWeight

/-! Apply both bounds to the actual fibers of a projection. -/
set_option autoImplicit false
noncomputable section
namespace OnlineReachabilityPreservers.Twin
open Finset
variable {E : Type*} {n p M : ℕ} {s : ℝ} {S : Finset E} {f : E → Fin p}

def Envelope (S : Finset E) (f : E → Fin p) (n : ℕ) (s : ℝ) : Prop :=
  ∀ T ⊆ S, (T.card:ℝ) ≤ s*weight n (T.image f).card

theorem Envelope.excess (bound : Envelope S f n s)
    (hp : 0 < p) (big : 8*p ≤ M) (hs : 0 ≤ s) (eq : s*weight n p = M) :
    2*((∑ i, (projectionFiberCard S f i-4*M/p) : ℕ):ℝ) ≤ s*((n:ℝ)*root p) := by
  classical
  let D := 4*M/p
  let A := univ.filter fun i => D < projectionFiberCard S f i
  let T := S.filter fun x => f x ∈ A
  have img : T.image f ⊆ A := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp hx).2
  have total : (∑ i, (projectionFiberCard S f i-D))+D*A.card = T.card := by
    rw [← sum_filter_of_ne (p := fun i => D < projectionFiberCard S f i)
      (fun i _ hi => lt_of_not_ge fun h => hi (Nat.sub_eq_zero_of_le h))]
    change (∑ i ∈ A, (projectionFiberCard S f i-D))+D*A.card = T.card
    rw [mul_comm D,← smul_eq_mul,← sum_const,← sum_add_distrib]
    calc
      _ = ∑ i ∈ A, projectionFiberCard S f i :=
        sum_congr rfl fun _ h => Nat.sub_add_cancel (mem_filter.mp h).2.le
      _ = T.card := by unfold projectionFiberCard; rw [sum_card_fiberwise_eq_card_filter]
  apply clip (q:=A.card) hp big hs eq
  rw [← Nat.cast_mul,← Nat.cast_add,total]
  exact (bound T (filter_subset _ _)).trans
    (mul_le_mul_of_nonneg_left (mono le_rfl (card_le_card img)) hs)

theorem Envelope.minimal (bound : Envelope S f n s)
    (mass : S.card = M) (big : 8*p ≤ M) (hs : 0 ≤ s) (eq : s*weight n p = M)
    (i : Fin p) : 2 ≤ projectionFiberCard S f i := by
  classical
  let T := S.filter fun x => f x ≠ i
  have small : (T.image f).card < p := by
    have sub : T.image f ⊆ univ.erase i := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact mem_erase.mpr ⟨(mem_filter.mp hx).2,mem_univ _⟩
    simpa using (card_le_card sub).trans_lt (card_erase_lt_of_mem (mem_univ i))
  have part : projectionFiberCard S f i + T.card = M :=
    (card_filter_add_card_filter_not (s:=S) (fun x => f x = i)).trans mass
  apply deletion small big hs eq
  rw [← part,Nat.cast_add,add_comm]
  exact add_le_add_left (bound T (filter_subset _ _)) _

end OnlineReachabilityPreservers.Twin
