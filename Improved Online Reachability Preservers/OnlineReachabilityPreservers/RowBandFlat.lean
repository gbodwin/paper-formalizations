import OnlineReachabilityPreservers.RowBandCleaning
import OnlineReachabilityPreservers.ComparisonEnvelope

/-! Equal positive lengths give a test with no hypothesis on the degrees.
An overshoot of the input mass can be removed by taking prefixes. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.RowBand
open Finset Comparison
local notation "Before" => SourceAudit.BeforeIn
variable {n p k M B C : ℕ}

/-- The indexed witness may have total mass greater than M. -/
def Flat (n p k M C : ℕ) : Prop :=
  ∃ v ≤ n, ∃ q ≤ p, ∃ h : ℕ, 0 < q ∧ 0 < h ∧ M ≤ C * (q*h) ∧
    ∃ rows : Family v q, (∀ i, (rows i).Nodup) ∧ HalfBridgeFree (Before rows) k ∧
      ∀ i, (rows i).length = h

theorem shorten {rows : Family n p} (nd : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) k) {h : ℕ} (enough : ∀ i, h ≤ (rows i).length) :
    ∃ out : Family n p, (∀ i, (out i).Nodup) ∧ HalfBridgeFree (Before out) k ∧
      ∀ i, (out i).length = h := by
  let out (i) := (rows i).take h
  have sub (i) : (out i).Sublist (rows i) := List.take_sublist ..
  exact ⟨out,fun i => (sub i).nodup (nd i),
    localOrderAdmissible_of_sublist (half := true) nd sub free,
    fun i => by simp only [out,List.length_take,min_eq_left (enough i)]⟩

theorem Clean.flat (h : Clean n p k M C) (pos : 0 < M) : Flat n p k M (4*C) := by
  obtain ⟨v,hv,q,hq,rows,nd,ok,low,_,caps⟩ := h
  let T := ∑ i, (rows i).length
  have good : 0 < T := Nat.pos_of_mul_pos_left (pos.trans_le low)
  have ne : (univ : Finset (Fin q)).Nonempty := by
    by_contra! empty
    simp [T,empty] at good
  obtain ⟨i,_,least⟩ := exists_min_image univ (fun i => (rows i).length) ne
  have pq : 0 < q := Nat.zero_lt_of_lt i.isLt
  let a := (rows i).length
  have minSize : T ≤ 4 * (q * a) := by
    have b := (caps.2 i).1
    rw [Fintype.card_fin] at b
    have real : (T : ℝ) ≤ a * 4 * (q : ℝ) :=
      (div_le_iff₀ (by positivity : 0 < (q : ℝ))).mp
        ((div_le_iff₀ (by norm_num : (0:ℝ) < 4)).mp b)
    rw [show 4 * (q*a) = a*4*q by ring]
    exact_mod_cast real
  refine ⟨v,hv,q,hq,a,pq,Nat.pos_of_mul_pos_left
    (Nat.pos_of_mul_pos_left (good.trans_le minSize)),?_,shorten nd ok (fun j => least j (mem_univ _))⟩
  exact low.trans ((Nat.mul_le_mul_left C minSize).trans_eq (by ring))

theorem Flat.short (h : Flat n p k M C) (long : p ≤ M) :
    Short n p k M (max 2 C) 1 := by
  obtain ⟨v,hv,q,hq,a,pq,_,keep,rows,nd,ok,len⟩ := h
  let b := min a (M/q)
  obtain ⟨out,ss,legal,same⟩ := shorten nd ok (h := b) (fun i => (min_le_left ..).trans_eq (len i).symm)
  have total : (∑ i, (out i).length) = q*b := by simp [same]
  refine ⟨v,hv,q,hq,out,ss,legal,?_,?_,?_⟩
  · rw [total]
    rcases le_total a (M/q) with low|high
    · rw [show b = a from min_eq_left low]
      exact keep.trans (Nat.mul_le_mul_right _ (le_max_right ..))
    rw [show b = M/q from min_eq_right high]
    refine le_trans ?_ (Nat.mul_le_mul_right (q*(M/q)) (le_max_left 2 C))
    have enough := Nat.le_mul_of_pos_right q (Nat.div_pos (hq.trans long) pq)
    have := Nat.mod_add_div M q
    have := Nat.mod_lt M pq
    omega
  · rw [total]
    exact (Nat.mul_le_mul_left q (min_le_right a (M/q))).trans (Nat.mul_div_le M q)
  intro i
  rw [same,total,one_mul]

theorem Flat.clean (h : Flat n p k M C) (long : p ≤ M) (pos : 0 < M)
    (lo : 6 ≤ k) (hi : k ≤ 8) : Clean n p k M (max 2 C * loss k 1) :=
  (h.short long).clean pos lo hi

end OnlineReachabilityPreservers.RowBand
