prelude
import Limit48
namespace Gap48
open JointCover Corridor Duo47 Corrected
variable {r x N L B : Nat}

theorem windows (s : Scale r x N) (e : (vs (x^30) L).length=N) (i : Fin 14) :
    Event38.Window (len (x^30) L i) N (x^10) 60 16 (x^10) (6*len (x^30) L i) := by
  have w := lengths (b:=x^30) (L:=L) i
  exact s.window (Nat.le_trans (Nat.pow_le_pow_right s.pos (by decide)) w.1)
    (Nat.le_trans w.2 (Nat.le_of_eq e))

theorem repair (s : Scale r x N) (e : (vs (x^30) L).length=N)
    {sol : Solvers (len (x^30) L) (V (x^30) L) (E (x^30) L)}
    (ok : Contract id (vertex (x^30) L) (edges (x^30) L) js H (fee r N x) 14 (x^10) N B sol) :
    let G := edges (x^30) L
    let draws := run id (vertex (x^30) L) G js H (fee r N x) 14 (LocalGraph.bits N)
      (x^10) (fun _ => x^10) (fun i => 6*len (x^30) L i) sol
    Branch38.risk (draws.map fun out => unite G [] (js.flatMap out))
      (fun Y => Rounding.result id G Y 1 ((80*16*H)^162) (N*(14*x^10)*H))
      (58+15*B) (N^5) := by
  have hq : 14 ≤ 14*(x+1)^4 := Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.zero_lt_succ _))
  have hn : (vs (x^30) L).length ≤ (x+1)^(20*4) := by
    rw [e,s.size];exact Nat.pow_le_pow_left (Nat.le_succ _) _
  have a := scaled (f:=1) (input:=edges (x^30) L) (K:=[]) (P:=fun _ => x^10)
    (Q:=fun i => 6*len (x^30) L i) (ready s e) ok (fun i _ => windows s e i) full
    simple (fun _ => Iff.rfl) (fun _ _ t => t) s.pos (by decide) hn
    (by simp) hq (budget s).2.2 (by decide) (by decide)
  have u : loss js.length B = 58+15*B := by rw [loss,js,List.length_finRange];omega
  rw [e,u,List.length_nil,Nat.zero_add] at a
  exact a
end Gap48
