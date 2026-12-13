import OnlineReachabilityPreservers.WindowArcCleaning

/-! Averaging the spans of returns across the possible rank choices. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.LastArc
open Finset Detour OrderedExpansion NarrowBudget HalfCrossing AllCrossings
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {src rows : Fin p → List (Fin n)}
  {i j a c b : Fin p} {x y z w u v t m : Fin n}
open Comparison RowBand
open scoped Classical
variable {d r : ℕ}

/-- A two-step return across blocks whose span is at least a 1/d
fraction of its source path length. The distance is in positions. -/
def LongReturn (src : Family n p) (W d : ℕ) (i : Fin p) (x : Fin n) :=
  ∃ y a, Route src x y a ∧ a.Nodup ∧ i ∉ a ∧ a.length ≤ 2 ∧
    y ∈ src i ∧ block src W i y < block src W i x ∧
    (src i).length ≤ d * ((src i).idxOf x - (src i).idxOf y)

noncomputable def longStarts (src : Family n p) (W d : ℕ) (i : Fin p) :=
  (src i).toFinset.filter (LongReturn src W d i)

theorem span_count (hit : x ∈ longStarts src W d i) :
    (src i).length ≤ d * ((range (src i).length).filter fun q =>
      Reaches src (fun _ => {q}) W i x).card := by
  obtain ⟨on,y,a,path,nd,off,len,mem,lt,far⟩ := mem_filter.mp hit
  rw [← Nat.card_Ioc] at far
  refine far.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro q h
  obtain ⟨l,r⟩ := mem_Ioc.mp h
  exact mem_filter.mpr ⟨mem_range.mpr (r.trans_lt
    (List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp on))),
    y,a,path,nd,off,len,mem,lt,q,mem_singleton_self q,l,r⟩

theorem best_rank (i : Fin p) (W d : ℕ) (src : Family n p) :
    ∃ q, (longStarts src W d i).card ≤
      d * (returning src (fun _ => {q}) W i).length := by
  by_cases pos : 0 < (src i).length
  case neg =>
    have e : src i = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (le_of_not_gt pos))
    exact ⟨0,by simp [longStarts,e]⟩
  let A := longStarts src W d i
  let S := range (src i).length
  let P (x : Fin n) (q : ℕ) := Reaches src (fun _ => {q}) W i x
  let count (q : ℕ) := (returning src (fun _ => {q}) W i).length
  obtain ⟨q,_,largest⟩ := exists_max_image S count ⟨0,mem_range.mpr pos⟩
  have countBound (m : ℕ) (mem : m ∈ S) : (A.filter fun x => P x m).card ≤ count q := by
    refine le_trans ?_ (largest m mem)
    apply le_trans _ (List.toFinset_card_le _)
    apply card_le_card
    intro x h
    obtain ⟨xa,hit⟩ := mem_filter.mp h
    exact List.mem_toFinset.mpr (mem_returning.mpr
      ⟨List.mem_toFinset.mp (mem_filter.mp xa).1,hit⟩)
  refine ⟨q, Nat.le_of_mul_le_mul_left ?_ pos⟩
  calc
    _ = ∑ _x ∈ A, (src i).length := by rw [sum_const,nsmul_eq_mul,mul_comm]; rfl
    _ ≤ ∑ x ∈ A, d * (S.filter (P x)).card :=
      sum_le_sum (fun x h => span_count h)
    _ = d * ∑ m ∈ S, (A.filter fun x => P x m).card := by
      simp only [← mul_sum,card_filter]
      rw [sum_comm]
    _ ≤ d * ∑ _m ∈ S, count q := Nat.mul_le_mul_left _ (sum_le_sum countBound)
    _ = _ := by rw [sum_const,nsmul_eq_mul,show S.card = (src i).length from card_range _,
                  mul_left_comm]; rfl

theorem long_test (large : mass src ≤ r * ∑ i, (longStarts src (mass src / p) d i).card) :
    ∃ Q, WindowTest src (r*d) 0 Q := by
  let W := mass src / p
  choose cut bound using fun i => best_rank i W d src
  refine ⟨_,single_test cut (large.trans ?_)⟩
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  unfold mass
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  have eq : returning src (fun _ => {cut i}) W i = returning src (fun k => {cut k}) W i := by
    unfold returning
    congr 1
  have h := bound i
  rw [eq] at h
  exact h

end OnlineReachabilityPreservers.LastArc
