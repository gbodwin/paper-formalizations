import Spanning.OutPrice
import Spanning.OutQuota

namespace Spanning.Out
open Finset Shuffle Adjacency
variable {n c C d M : ℕ} {I : Input n}
  {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K] {ε : K}

def edgeRate (n : ℕ) := (extra n+1)*
  (effort (trials n) (Nat.clog 2 n)+55+(stepPrice n+6))

def fixedRate (n : ℕ) := 48*(extra n+1)+16+Nat.clog 2 n*40+6

def rate (n c C : ℕ) := (c*Nat.clog 2 n+4*C)*edgeRate n+fixedRate n

theorem price_parts (hn : 2 ≤ n) (d : ℕ) :
    allowance n d ≤ n*(d*edgeRate n+fixedRate n) := by
  unfold allowance buildCost edgeRate fixedRate
  linarith

theorem rate_ok (hn : 2 ≤ n) (ep : 0 < ε) (es : ε ≤ 1) (c C : ℕ) :
    (allowance n (request n c C ε) : K) ≤ (n:K)*rate n c C/ε := by
  apply le_trans (Nat.cast_le.mpr (price_parts hn _))
  rw [le_div_iff₀ ep,Nat.cast_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [rate,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,add_mul,mul_right_comm]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    push_cast
    exact request_small _ _ _ ep es
  · exact mul_le_of_le_one_right (Nat.cast_nonneg _) es

def Good (I : Input n) (ε : K) (c C : ℕ) (q : Memory.CPU.Task (Option (RAM.Local n))) :=
  (q.steps:K) ≤ (n:K)*rate n c C/ε ∧
    ∃ a G, q.val = some a ∧ RAM.Readable a ∧ Answers (readSSS n) a I G ∧
      Spans I.graph G ∧ (G.card:K) ≤ (1+ε)*n

open Classical in
theorem alternative (source : Holm c C) (cp : 0 < C)
    (I : Input n) (hn : 2 ≤ n) (ep : 0 < ε) (es : ε ≤ 1) :
    let d := request n c C ε
    Polylog readSSS (fun _ a => RAM.Readable a) ∧
    n^93*(univ.filter fun x : SeedFor I d =>
      ¬Good I ε c C (obtainOracle I d x)).card ≤ Fintype.card (SeedFor I d) := by
  intro d
  obtain ⟨dp,cut,enough⟩ := request_ok n c cp ep
  refine ⟨fast_sss,?_⟩
  apply le_trans _ (receive source I hn dp cut enough)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro x hx
  obtain ⟨m,bad⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨m,fun success => bad ?_⟩
  obtain ⟨cost,a,G,eq,safe,serve,span,small⟩ := meets hn success
  refine ⟨(Nat.cast_le.mpr cost).trans (rate_ok hn ep es c C),a,G,eq,safe,serve,span,?_⟩
  have b := small.trans (Nat.add_le_add_right (Nat.sub_le n 1) _)
  apply (Nat.cast_le.mpr b).trans
  rw [Nat.cast_add,add_mul,one_mul]
  exact add_le_add le_rfl (Nat.floor_le (by positivity))

end Spanning.Out
