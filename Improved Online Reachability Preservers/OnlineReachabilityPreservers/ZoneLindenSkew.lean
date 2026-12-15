import OnlineReachabilityPreservers.ZoneLindenMaximum

/-! If cleaning fails, every positive optimum has strictly unequal normalized supports. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Linden
open Finset SharedBins Kestrel
variable {n p M k r q t : ℕ} {half : Bool} {rows : Fin p → List (Fin n)}
  {C : Finset (Fin n)} {B : Finset (Fin p)}

theorem skew {N P c b m : ℕ} (pn : 0 < N) (pp : 0 < P) (pb : 0 < b)
    (pM : 0 < M)
    (prod : M*c*(M*b) ≤ N*m*(P*m)) (high : 2*(N*m) < M*c) :
    2*(M*b) < P*m ∧ 4*(N*b) < P*c := by
  have low : 2*(M*b) < P*m := by
    apply Nat.lt_of_mul_lt_mul_left (a:=N*m)
    nlinarith only [prod,Nat.mul_lt_mul_of_pos_right high (Nat.mul_pos pM pb)]
  refine ⟨low,?_⟩
  apply Nat.lt_of_mul_lt_mul_left (a:=M)
  nlinarith only [Nat.mul_lt_mul_of_pos_left low pn, Nat.mul_lt_mul_of_pos_left high pp]

theorem optimalSkew (h : Failure half n p k (mass rows) rows)
    (pc : 0 < C.card) (pb : 0 < B.card) (pm : 0 < mass (box rows C B))
    (opt : Optimal rows C B) :
    let m := mass (box rows C B)
    let M := mass rows
    (2*(n*m) < M*C.card ∧ 2*(M*B.card) < p*m ∧ 4*(n*B.card) < p*C.card) ∨
    (2*(p*m) < M*B.card ∧ 2*(M*C.card) < n*m ∧ 4*(p*C.card) < n*B.card) := by
  have pos : 0 < mass rows := by have := h.dense; have := h.hn; omega
  have prod := opt.product
  rcases lt_or_ge (2*(n*mass (box rows C B))) (mass rows*C.card) with x|x
  · exact Or.inl ⟨x,skew h.hn h.hp pb pos prod x⟩
  rcases lt_or_ge (2*(p*mass (box rows C B))) (mass rows*B.card) with y|y
  · rw [mul_comm (mass rows*C.card),mul_comm (n*mass (box rows C B))] at prod
    exact Or.inr ⟨y,skew h.hp h.hn pc pos prod y⟩
  have s : On (box rows C B) C B :=
    ⟨(fun v u => by rw [column,ite_eq_right u]), (fun i u => by rw [row,ite_eq_right u])⟩
  exact (joint (h.sub boxPart) s pc pb pm (opt.left h.ss pb) (opt.right h.ss pc) x y prod).elim

end OnlineReachabilityPreservers.Linden
