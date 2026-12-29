import LinkAllowance
namespace GraphRegularity.Gate.Trial.Handoff
open Machine Addr Cost
variable {n r w j k κ U : ℕ} {τ ε : ℚ} {A : MatrixQ n} {g : Fin n → Fin n → Bool}
namespace Price
open Growth in
theorem scaleG : Poly total (fun a => scale a.n a.k a.κ) :=
  plug (g_Trial_wd first (g_Trial_toleranceBits first second third) third) nG kG κG
theorem tollG : Poly total (fun p => toll (scale p.n p.k p.κ) p.v) := by
  obtain ⟨d,u⟩ := add (g_Trial_Handoff_successCost nG scaleG rankG joinG)
    (g_Trial_Handoff_fallbackCost countG scaleG countExp)
  refine ⟨d,fun p => le_trans ?_ (u p)⟩
  rcases p with ⟨n,k,κ,e,v,h⟩
  cases v with
  | none => exact Nat.le_add_left _ _
  | some R => exact Nat.le_add_right _ _
theorem localG : Poly total (fun p => truncatedLocal p.n p.k p.κ + fastCalls p.n +
    (toll (scale p.n p.k p.κ) p.v + 1)) :=
  add (plug Growth.fastG nG kG κG) (add tollG (constant 1))
end Price
def limit (n k κ e d U : ℕ) := (n+k+κ+2^e+2)^d + fastCalls n * U
theorem prices :
    ∃ d : ℕ, ∀ {n e : ℕ} (k κ U : ℕ) (v : Option (Machine.Record n)), Limited e v →
      charge k κ U v ≤ limit n k κ e d U := by
  obtain ⟨d,u⟩ := Price.localG
  refine ⟨d,?_⟩
  intro n e k κ U v hv
  have h : truncatedLocal n k κ + fastCalls n + (toll (scale n k κ) v + 1)
      ≤ (n+k+κ+2^e+2)^d := u ⟨n,k,κ,e,v,hv⟩
  unfold charge limit Box.join
  omega
end GraphRegularity.Gate.Trial.Handoff
