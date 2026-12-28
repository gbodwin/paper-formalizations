import TwoSafety
namespace CheckTemporal
open RestorableShortestPaths Binary Distributed Truncated Local Blocks DeliveryBudget Discovery
variable {n c σ H bits j t k m q : Nat} {x : Fin n} {N : List (Fin n)}
  {P P' : Neighbors n} {A A' : State n} {a a' : Shift (addresses₁ n) q}
  {net net' : Inputs n} {S S' : Finset (Fin n)}

variable {m' : Nat} {edge : Fin m → Arc (Fin n)} {edge' : Fin m' → Arc (Fin n)}

theorem all₃_safe {z : Tape₃ n m c σ} {z' : Tape₃ n m' c σ}
    (hn : 2 ≤ n) (hs : 0 < σ) (hsn : σ ≤ n) (D : Nat)
    (hp : P x=P' x) (ht : distribute (ordered edge) z.1 x=distribute (ordered edge') z'.1 x)
    (hsx : x ∈ S ↔ x ∈ S') (hr : x ∈ roots z.2.1 ↔ x ∈ roots z'.2.1)
    (hq : x ∈ roots z.2.2.1 ↔ x ∈ roots z'.2.2.1)
    (hw : privateWord z.2.2.2 x = privateWord z'.2.2.2 x) :
    Safe (P x) x (all₃ P edge D S z) (all₃ P' edge' D S' z')
      (acknowledge P (PortExecution.outputs₃ P edge c (pipeline n σ D 8) S z) x =
       acknowledge P' (PortExecution.outputs₃ P' edge' c (pipeline n σ D 8) S' z') x) := by
  let t := distribute (ordered edge) z.1
  let t' := distribute (ordered edge') z'.1
  let M := setup P t
  let M' := setup P' t'
  let U := S ∪ roots z.2.1
  let U' := S' ∪ roots z'.2.1
  let Q := U ∪ roots z.2.2.1
  let Q' := U' ∪ roots z'.2.2.1
  let j := pipeline n σ D 8
  let L := target n c (root n σ 8)
  have he : x ∈ U ↔ x ∈ U' := by simp only [U,U',Finset.mem_union,hsx,hr]
  have eq : x ∈ Q ↔ x ∈ Q' := by simp only [Q,Q',Finset.mem_union,he,hq]
  let μ := middle n σ (root n σ 8)
  let T := target n c ((root n σ 8)^2)
  have hroot := root_spec hs hsn (show 0 < 8 by decide)
  have hm : 0 < μ := lt_min (hs.trans_le hsn)
    (Nat.mul_pos (Nat.mul_pos (by decide) hs) (Nat.pow_pos hroot.pos))
  have limit₁ := wire_limit hn (show 1 ≤ 20*n*n from Nat.mul_pos (by omega) (by omega)) c
  have limit := wire_limit hn (delay_small hn hm (show μ ≤ n from min_le_left ..) (show L ≤ n+1 from min_le_right ..)) c
  have ih := intro_safe hp ht
  have il : Fixed (introSlot t) 1 := fun _ _ => rfl
  have ir : Fixed (introSlot t') 1 := fun _ _ => rfl
  have hf := setup_fits P t x
  have a := bfs_fixed hn M c j S
  have a' := bfs_fixed hn M' c j S'
  have b := bfs_fixed hn M c j U
  have b' := bfs_fixed hn M' c j U'
  have d := bfs_fixed hn M c j Q
  have d' := bfs_fixed hn M' c j Q'
  have st := ih.next il ir (fun e =>
    ((bfs_safe e hf hsx c j).next a a' (fun _ => bfs_safe e hf he c j)).next
      (a.cat b) (a'.cat b') (fun _ => bfs_safe e hf eq c j))
  have first := il.cat ((a.cat b).cat d)
  have first' := ir.cat ((a'.cat b').cat d')
  let k := roundsLog n c
  have mid := st.next first first' (fun r => delay_safe hn limit hp r.2.1.2 r.1 hf hw k)
  have f := first.cat (B:=delayed P (live M (distanceSize n (c+5)) U j) M
    (distanceSize n (c+5)) μ L k z.2.2.2) (fun u v => (delayed_ok hn limit ..).1)
  have f' := first'.cat (B:=delayed P' (live M' (distanceSize n (c+5)) U' j) M'
    (distanceSize n (c+5)) μ L k z'.2.2.2) (fun u v => (delayed_ok hn limit ..).1)
  have ser := mid.next f f' (fun r => serial_safe hn limit₁ hp r.1.2.1.1 r.1.1 hf σ T)
  have g := f.cat (B:=serial P (live M (distanceSize n (c+5)) S j) M
    (distanceSize n (c+5)) σ T) (fun u v => (serial_ok hn limit₁ ..).1)
  have g' := f'.cat (B:=serial P' (live M' (distanceSize n (c+5)) S' j) M'
    (distanceSize n (c+5)) σ T) (fun u v => (serial_ok hn limit₁ ..).1)
  have out := ser.next g g' (fun r =>
    last_safe (a:=PortExecution.outputs₃ P edge c j S z)
      (b:=PortExecution.outputs₃ P' edge' c j S' z') hp (by
        funext y
        simp only [PortExecution.outputs₃,PortExecution.notices₃,PortExecution.notices₂,merge,baseNote]
        exact congrArg₂ Bool.or (congrArg₂ Bool.or
          (congrArg (fun row => decide (y ∈ parents row)) r.1.1.2.2)
          (congrFun r.1.2 y)) (congrFun r.2 y)))
  exact out.weaken And.right
#print axioms all₃_safe
end CheckTemporal
