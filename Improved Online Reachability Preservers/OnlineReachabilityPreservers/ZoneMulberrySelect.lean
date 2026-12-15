import OnlineReachabilityPreservers.ZoneMulberrySecant

/-! Choose any set of rows and shorten them before splitting vertices.
Rows outside the selection are empty and incur no path charge. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Mulberry
open Finset HundredMean
local notation "Before" => SourceAudit.BeforeIn
variable {n p M k r S T : ℕ} {rows : Fin p → List (Fin n)} {B : Finset (Fin p)}

structure Bad (rows : Fin p → List (Fin n)) (k M : ℕ) : Prop where
  ss : ∀ i, (rows i).Nodup
  free : BridgeFree (Before rows) k
  size : (∑ i, (rows i).length) = M
  hn : 0 < n
  hp : 0 < p
  dense : 8*n ≤ M
  long : 8*p ≤ M
  fail : ¬Result n p k M

def bandMass (rows : Fin p → List (Fin n)) (M r : ℕ) (B : Finset (Fin p)) :=
  p * ∑ i ∈ B, min (r*(4*M/p)) (rows i).length

theorem Bad.pos (h : Bad rows k M) : 0 < p*M :=
  Nat.mul_pos h.hp (by have := h.hp; have := h.long; omega)

theorem Bad.select (h : Bad rows k M) (B : Finset (Fin p)) (pr : 0 < r) :
    let u := bandMass rows M r B
    u ≤ p*M ∧ ∃ v : ℕ, 31*(p*M)*u ≤ 31*(p*M)*v + 2*u^2 ∧
      18*v ≤ 5*(p*M + r*M*B.card) ∧ (r = 1 → 2*v ≤ p*M) := by
  let L := r*(4*M/p)
  let sub (i : Fin p) := if i ∈ B then (rows i).take L else []
  have part (i) : (sub i).Sublist (rows i) := by
    unfold sub
    split
    · exact List.take_sublist _ _
    exact List.nil_sublist _
  have simple (i) := (part i).nodup (h.ss i)
  have ok : BridgeFree (Before sub) k :=
    localOrderAdmissible_of_sublist (half:=false) h.ss part h.free
  let S := ∑ i, (sub i).length
  have le : S ≤ M := (sum_le_sum fun i _ => (part i).length_le).trans_eq h.size
  have eq : bandMass rows M r B = p*S := by
    unfold bandMass S
    have em (i) (hi : i ∉ B) : (sub i).length = 0 := by simp [sub,hi]
    rw [← sum_subset (subset_univ B) (f:=fun i => (sub i).length) (fun i _ => em i)]
    exact congrArg (p*·) (sum_congr rfl fun i hi => by simp [sub,hi,L])
  obtain ⟨A,a,loss⟩ := trim sub simple ok h.hn h.hp le rfl h.dense h.long
  let X := splitListVertices sub (4*M/n)
  let d := fun i => (HundredMean.marks X A i).card
  have len (i) : d i ≤ (sub i).length :=
    ((card_le_card inter_subset_left).trans (List.toFinset_card_le (X i))).trans_eq
      (splitListVertices_length sub _ i)
  have width (i) : d i ≤ r*(4*M/p) := by
    refine (len i).trans ?_
    by_cases hi : i ∈ B <;> simp [sub,L,hi]
  have same : (∑ i ∈ B, d i) = ∑ i, d i :=
    sum_subset (subset_univ B) fun i _ away => Nat.eq_zero_of_le_zero (by simpa [sub,away] using len i)
  dsimp only
  rw [eq]
  refine ⟨Nat.mul_le_mul_left p le,p*(∑ i, d i),?_,?_,?_⟩
  · change 31*M*S ≤ 31*M*(∑ i, d i) + 2*S^2 at loss
    nlinarith only [Nat.mul_le_mul_left (p*p) loss]
  · have fee := a.colored h.fail B pr
    change 36*p*(∑ i ∈ B, min (r*(4*M/p)) (d i)) ≤ _ at fee
    simp_rw [min_eq_right (width _)] at fee
    rw [same] at fee
    nlinarith only [fee]
  intro one
  have fee := a.plain h.fail
  change 4*p*(∑ i, min (4*M/p) (d i)) ≤ _ at fee
  simp only [one,one_mul] at width
  simp_rw [min_eq_right (width _)] at fee
  nlinarith only [fee]

end OnlineReachabilityPreservers.Mulberry
