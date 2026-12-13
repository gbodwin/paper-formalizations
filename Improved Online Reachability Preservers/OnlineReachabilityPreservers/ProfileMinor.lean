import OnlineReachabilityPreservers.ProfilePack

/-! A common linear lower estimate at every pair of interior fractions.
One unit pays for the marked supports. The other pays for the remainder. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Profile
open Finset
variable {n p N P t i j k M : ℕ} {half : Bool}

theorem error {A B D T : ℕ} (it : 1 ≤ i) (jt : 1 ≤ j) (top : j ≤ t)
    (loss : t*D ≤ M) (total : A+B+D=M)
    (pack : (i-1)*A+(j-1)*B ≤ t*T) :
    i*A+j*(M-A) ≤ t*T+2*M := by
  have eq : M-A=B+D := by omega
  have e₁ : i*A=(i-1)*A+A := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel it]
  have e₂ : j*B=(j-1)*B+B := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel jt]
  have e₃ := (Nat.mul_le_mul_right D top).trans loss
  rw [eq,mul_add]
  omega

structure Parts (paths : Fin P → List (Fin N)) (t M : ℕ) where
  R : Finset (Fin P × Fin N)
  V : Finset (Fin P × Fin N)
  dis : Disjoint R V
  rs : R ⊆ pieceIncidences paths univ
  vs : V ⊆ pieceIncidences paths univ
  rc : t*(R.image Prod.fst).card ≤ P
  vc : t*(V.image Prod.snd).card ≤ N
  D : ℕ
  loss : t*D ≤ M
  total : R.card+V.card+D=M

theorem Parts.minor {paths : Fin P → List (Fin N)} (s : Parts paths t M)
    (ss : ∀ a, (paths a).Nodup) (ok : localOrderAdmissible half k paths)
    (it : 1 ≤ i) (jt : 1 ≤ j) (hi : i ≤ t) (hj : j ≤ t)
    (nf : i*N ≤ t*n) (pf : j*P ≤ t*p) :
    ∃ out : Fin p → List (Fin n), (∀ a, (out a).Nodup) ∧
      localOrderAdmissible half k out ∧
      i*s.R.card + j*(M-s.R.card) ≤ t*(∑ a, (out a).length)+2*M := by
  obtain ⟨out,nd,legal,mass⟩ := pack paths ss ok s.R s.V s.dis s.rs s.vs s.rc s.vc
    (by omega) (show i-1 ≤ t by omega) (show j-1 ≤ t by omega)
    (by rwa [Nat.sub_add_cancel it]) (by rwa [Nat.sub_add_cancel jt])
  exact ⟨out,nd,legal,error it jt hj s.loss s.total mass⟩

end OnlineReachabilityPreservers.Profile
