prelude
import Drive53
namespace Repair52
open JointCover Coordinate Event38 Select49 Prose51 Duo47 Branch38 ClusterLaw Corrected
variable {u x N t D W f q β : Nat}
  {G K input : List (LocalGraph.E N)} {J : Type} [DecidableEq J]
  {js : List J} {ts : J → List (Fin N)}

def loss53 (N : Nat) := (N*N+1)*(N*N*2)

theorem uniform53 (hn : 0<N) (ht : 1≤t) (pf : 1≤f)
    (ch : mode D β) (nd : input.Nodup) (loop : ∀ e ∈ input, e.1≠e.2) :
    (t=1 ∨ N≤f ∨ N<threshold N 1 D^40) ∧ risk [input] (Goal input f t D) (loss53 N) (N^5) ∨
    ¬(t=1 ∨ N≤f ∨ N<threshold N 1 D^40) ∧ ∃ u x W, Scale N t (threshold N 1 D) u x ∧
      W^(2*u)≤f^(2*u)*N ∧ f^(2*u)*N<(W+1)^(2*u) ∧
      (∃ pick, Valid (N:=N) pick D β u x) ∧
      ∀ pick, Valid pick D β u x →
        risk (driver input pick D u W (N*N+1) input []) (Goal input f t D) (loss53 N) (N^5) := by
  have pd : 0<D := by unfold mode at ch;omega
  by_cases cheap : t=1 ∨ N≤f ∨ N<threshold N 1 D^40
  · obtain ⟨b,a,h,⟨sub,walk⟩,s⟩ := keep nd hn pf cheap (rho N D)
    left
    refine ⟨cheap,?_⟩
    apply sure
    refine ⟨b,a,h,⟨sub,?_⟩,s⟩
    intro F nd' hk i j w p
    obtain ⟨l,z,e,k⟩ := walk F nd' hk i j w p
    have pos : 1≤(480*D*t^22)^(42*t) :=
      Nat.pow_pos (Nat.mul_pos (Nat.mul_pos (by decide) pd) (Nat.pow_pos ht))
    exact ⟨l,z,Nat.le_trans e (Nat.mul_le_mul_left _ pos),k⟩
  have h : 2≤t ∧ f≤N ∧ threshold N 1 D^40≤N := by omega
  obtain ⟨u,x,z⟩ := schedule hn h.1 (Nat.le_trans (by decide) (terms N 1 D).1) h.2.2
  obtain ⟨W,l,r,a,b⟩ := chooseW z pf
  refine .inr ⟨cheap,u,x,W,z,l,r,available z ch,?_⟩
  intro pick valid
  have len := simple_size (phys:=id) LocalGraph.mem (fun _ _ h => h) input nd
  rw [LocalGraph.size] at len
  exact adaptive z hn pd pf h.2.1 a b valid nd _ (start _ _ _ _ _ _ _) nd loop (Nat.lt_succ_of_le len)
end Repair52
