prelude
import Prune49
namespace Select49
open JointCover Coordinate Event38 Duo47
variable {J V : Type} [DecidableEq V] {G : List (V × V)}
  {js : List J} {ts : J → List V} {W h s q B N t c x f r T : Nat} {nodes : List V}

theorem windows (pad : Padded G js ts q) (hv : ∀ z, z ∈ nodes) (num : nodes.length=N)
    (low : 36 ≤ floorLoad W B) (high : 216*Sharp.floorDeg Sharp.K N ≤ floorLoad W B)
    (hops : N ≤ (floorLoad W B)^t) (i : J) (m : i ∈ chosen js ts W B) :
    Window (order ts i) N (floorLoad W B) 60 (2*t) (floorLoad W B) (6*order ts i) := by
  obtain ⟨a,d⟩ := List.mem_filter.mp m
  have e := of_decide_eq_true d
  have top : order ts i ≤ N := Nat.le_trans
    ((pad.distinct _ a).length_le_of_subset (fun z _ => hv z)) (Nat.le_of_eq num)
  exact calibrate (A:=1) (by omega) top (Nat.le_refl _) (by simp) (by decide) low
    (by omega) (by rw [Nat.mul_one];exact high) (Nat.le_trans top hops)

def fee (N W B L : Nat) := max (400*LocalGraph.bits N) (bill N W 1 B L)

theorem setup (pad : Padded G js ts q) (ex : Expands G W h s B) (wide : 0<s*h)
    (loop : ∀ e ∈ G, e.1≠e.2) (pw : 0<W) (pb : 0<B)
    (diam : Short G ts (chosen js ts W B) h)
    (hv : ∀ z, z ∈ nodes) (num : nodes.length=N)
    (nd : G.Nodup) (mg : 0<G.length) (hn : 0<N) (hq : 0<q) :
    Setup (n:=order ts) id (vert ts) G (chosen js ts W B) (reg ts)
      q h (floorLoad W B) (s*h) (fee N W B (s*h)) N (LocalGraph.bits N) (LocalGraph.bits N) := by
  have hj : 400*LocalGraph.bits N ≤ fee N W B (s*h) := Nat.le_max_left _ _
  have hc : 0 < fee N W B (s*h) :=
    Nat.lt_of_lt_of_le (by unfold LocalGraph.bits;omega) hj
  refine ⟨geo pad ex wide loop pw pb diam,?_,?_,nd,mg,hn,hc,hq,hj,simpleBudget hn ?_,
    Nat.le_trans (Nat.pow_le_pow_right hn (by decide : 5≤8)) (Nat.le_of_lt (LocalGraph.power N))⟩
  · intro i u x y e
    exact Fin.ext ((pad.distinct i (List.mem_filter.mp u).1).getElem_inj.mp e)
  · have a := allShort hv nd ex pw wide 1
    rw [num,Nat.one_mul] at a
    have cap : floorLoad W B ≤ W := ceil pb pw (Nat.le_mul_of_pos_left _ pb)
    intro A g D d short load
    obtain ⟨b,b1,b2⟩ := a A g D d short (fun x => Nat.le_trans (load x) cap)
    exact ⟨b,b1,fun e => Nat.le_trans (b2 e) (Nat.le_max_right _ _)⟩
  · rw [←num]
    exact simple_size (phys:=id) hv (fun _ _ e => e) _ nd

theorem ratio (pw : 0<W) (pb : 0<B) (hx : 0<x)
    (hw : f*x^10 ≤ W) (hq : q ≤ r*(x+1)^4)
    (limit : 96*(B*60)*r*c*cost N T ≤ x^5) :
    f*((x+1)*(round (2*q*c)*cost N T)) ≤ floorLoad (floorLoad W B) 60 := by
  have z : 0<B*60 := Nat.mul_pos pb (by decide)
  apply Nat.le_trans (printed_ratio hx z hw hq limit)
  apply ceil z pw
  rw [Nat.mul_assoc]
  exact Nat.le_trans (floor_ok pb) (Nat.mul_le_mul_left _ (floor_ok (by decide)))
end Select49
