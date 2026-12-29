prelude
import Limits51
namespace Prose51
open JointCover Coordinate Event38 Duo47 Select49 Corrected Branch38
variable {u x N t D B W f q A P ρ β : Nat}
  {input K G : List (LocalGraph.E N)}

def mode (D β : Nat) := (D=16 ∧ β=3) ∨ (D=32 ∧ β=5)
def menu (G : List (LocalGraph.E N)) (D β u q : Nat) :=
  q^(β*u)≤N ∧ ∃ cs : List (List (Fin N)), Padded G (List.finRange cs.length) cs.get q ∧
    Short G cs.get (List.finRange cs.length) (D*u)

theorem construct (z : Scale N t (threshold N B D) u x) (choice : mode D β)
    (G : List (LocalGraph.E N)) :
    ∃ q, 0<q ∧ q≤3*u*(x+1)^7 ∧ menu G D β u q := by
  obtain ⟨ca,a,cb,b⟩ := covers z (terms N B D).2.1 G
  have d := z.large
  have h := z.two
  have el : L N ≤ x := Nat.le_trans (Nat.le_self_pow (by decide : 2≠0) _)
    (Nat.le_trans (terms N B D).2.1 z.big)
  have fit : x^6*L N ≤ 3*u*(x+1)^7 := by
    apply Nat.le_trans _ (Nat.le_mul_of_pos_left _ (by omega))
    rw [Nat.pow_succ (x+1) 6]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega)
  rcases choice with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨_,Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.succ_pos _),fit,a,ca⟩
  · exact ⟨x^3*L N,Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.succ_pos _),
      Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by decide))) fit,b,cb⟩

theorem liveCase (z : Scale N t (threshold N B D) u x) (hn : 0<N)
    (ch : mode D β) (pb : 0<B) (pf : 1≤f) (fn : f≤N)
    (lw : f*x^10≤W) (up : W≤f*(x+1)^10)
    (r : Residual G input K W B u D) (priceK : K.length≤N*f*(x+1)^20*ρ) :
    ∃ b q, ∃ (cs : List (List (Fin N))),
      let js := List.finRange cs.length
      let ts := cs.get
      b^t≤N ∧ 0<q ∧ q≤3*u*(x+1)^7 ∧ q^(β*u)≤N ∧ Padded G js ts q ∧ Short G ts js (D*u) ∧
      (chosen js ts W B).length ≤ N*N ∧ Certified G input K f q W B u D js ts ∧
      K.length + allowance q N W B u D ≤ N*f*b*factor N B D ρ ∧
      reach u D ≤ (480*D*t^22)^(42*t) := by
  obtain ⟨q,pq,hq,lim,cs,pad,dia⟩ := construct z ch G
  have pd : 0<D := by unfold mode at ch;omega
  have pu : 0<u := by have := z.two;omega
  have pw := (weight z pb pf fn lw up).1
  obtain ⟨b,hb,size⟩ := total z hn pb pw up hq priceK
  refine ⟨b,q,cs,hb,pq,hq,lim,pad,dia,?_,calibrate z hn pb pd pf fn lw up r pad dia pq hq,
    size,stretch z.two z.le pd⟩
  let js := List.finRange cs.length
  let I := chosen js cs.get W B
  have sd : Short G cs.get I (D*u) := fun i m => dia i (List.mem_filter.mp m).1
  have geo := Select49.geo pad r.ex (Nat.mul_pos (Nat.pow_pos pu) (Nat.mul_pos pd pu)) r.loop pw pb sd
  have g := orders geo LocalGraph.mem
  rw [LocalGraph.size] at g
  have hβ : 0<β := by unfold mode at ch;omega
  have n : q≤N := Nat.le_trans (Nat.le_self_pow (Nat.ne_of_gt (Nat.mul_pos hβ pu)) _) lim
  apply Nat.le_trans _ (Nat.le_trans g (Nat.mul_le_mul_left N n))
  change I.length ≤ mass I _
  rw [←Nat.mul_one I.length,←mconst]
  apply mono
  intro i m
  exact Nat.le_trans (Nat.succ_pos _) (of_decide_eq_true (List.mem_filter.mp m).2)
end Prose51
