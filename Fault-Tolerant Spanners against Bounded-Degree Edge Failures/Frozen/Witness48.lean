prelude
import Arithmetic48
namespace Gap48
open JointCover Corridor Event38 PairLaw
variable {r x N L : Nat}
abbrev H := 4^20*12
def fee (r N x : Nat) := Coordinate.bill N (x^10) 1 (80*r) H

theorem host (s : Scale r x N) (e : (vs (x^30) L).length=N) :
    Coordinate.Expands (edges (x^30) L) (x^10) 12 (4^20) (80*r) ∧
    Pad.AllShort id (edges (x^30) L) 12 (x^10) H (fee r N x) := by
  have w : x^10 * 2696 ≤ x^30 := by
    rw [Nat.pow_add x 10 20]
    exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_trans (by decide) s.big)
      (Nat.le_self_pow (by decide) _))
  have m : Coordinate.Expands (edges (x^30) L) (x^10) 12 (4^20) (80*r) := by
    unfold Coordinate.Expands
    rw [Corridor.rep]
    have := s.large
    exact short (Nat.pow_pos s.pos) (by decide) w (by omega)
  have a := Coordinate.allShort full simple m (Nat.pow_pos s.pos) (by decide) 1
  rw [e,Nat.one_mul] at a
  exact ⟨m,a⟩

def Defect (x N : Nat) (v : Fin N → V (x^30) L) : Prop :=
    let fails := fun f => Ready (x^10) 60 16 f ∧ ¬ Possible v (x^10) f
    Branch38.risk (ER N (x^10) (6*N)) fails 1 (N^5) ∧
    Branch38.risk (Bits46.graphLaw N (x^10) (6*N) (LocalGraph.bits N)) fails 2 (N^5) ∧
    ∀ a P Q : Nat, 0<a → P≤Q → 0<Q →
      Sample.count (ER N P Q) (Viable v (x^10) (x^10) a)*x ≤ (ER N P Q).length*a

theorem attacks (s : Scale r x N) (h : x^30*x^30*x^15 < L)
    {v : Fin N → V (x^30) L} (surj : ∀ z, ∃ i, v i=z) : Defect x N v := by
  have hn : 0<N := by rw [s.size];exact Nat.pow_pos s.pos
  have win := s.window (n:=N) (by rw [s.size];exact Nat.pow_le_pow_right s.pos (by decide)) (Nat.le_refl _)
  have bad := s.bar h
  refine ⟨window_failure surj win bad,?_,?_⟩
  · have b := Bits46.graph_ok win (Nat.le_trans (Nat.pow_le_pow_right hn (by decide : 5≤8))
      (Nat.le_of_lt (LocalGraph.power N)))
    rw [←List.map_id (l:=Bits46.graphLaw _ _ _ _)]
    exact Duo47.map_risk b fun _ z =>
      ⟨z,barrier surj z.every (fun i => Nat.le_trans z.pos (z.low i)) bad⟩
  · intro a P Q ha hp hq
    refine everyRate surj s.pos ha hn ?_ ?_ ?_ bad hp hq
    · exact Nat.le_trans (by rw [s.size];exact Nat.le_self_pow (by decide) _) (Nat.le_self_pow (by decide) _)
    · rw [s.size,←Nat.pow_mul];exact Nat.pow_le_pow_right s.pos (by decide)
    · exact Nat.le_trans (Nat.mul_le_mul_right _ (by decide)) s.floor

theorem instance48 (r : Nat) (p : 1024≤r) :
    let x := 2^r
    let b := x^30
    let W := x^10
    let N := x^80
    ∃ L, (vs b L).length=N ∧
      (∀ z : V b L, ∃ l : List (V b L), l.Nodup ∧ l.length=b ∧ ∀ y ∈ l, graph z y) ∧
      Coordinate.Expands (edges b L) W 12 (4^20) (80*r) ∧
      Pad.AllShort id (edges b L) 12 W H (fee r N x) ∧
      Bounds.Neighborhood id (edges b L) [()] (fun _ => vs b L) 1 13 ∧
      ∃ v : Fin N → V b L, (∀ z, ∃ i, v i=z) ∧ (∀ i j, v i=v j → i=j) ∧ Defect x N v := by
  intro x b W N
  have s : Scale r x N := ⟨p,rfl,rfl⟩
  obtain ⟨L,e,h⟩ := size (r:=r) (by omega)
  obtain ⟨m,a⟩ := host s e
  let v (i : Fin N) := (vs b L).get ⟨i.val,Nat.lt_of_lt_of_eq i.isLt e.symm⟩
  have onto (z : V b L) : ∃ i, v i=z := by
    obtain ⟨i,k⟩ := List.get_of_mem (full z)
    exact ⟨⟨i.val,Nat.lt_of_lt_of_eq i.isLt e⟩,k⟩
  refine ⟨L,e,minimum,m,a,whole (Nat.pow_pos s.pos),v,onto,?_,attacks s h onto⟩
  intro i j q
  apply Fin.ext
  exact (clean (b:=b) (L:=L)).getElem_inj.mp q
end Gap48
