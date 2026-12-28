import JoinedSafety
namespace CheckTemporal
open RestorableShortestPaths Binary Distributed Truncated Local Blocks DeliveryBudget Discovery
variable {n c σ H bits j t k m q : Nat} {x : Fin n} {N : List (Fin n)}
  {P P' : Neighbors n} {A A' : State n} {a a' : Shift (addresses₁ n) q}
  {net net' : Inputs n} {S S' : Finset (Fin n)}

variable {m' : Nat} {edge : Fin m → Arc (Fin n)} {edge' : Fin m' → Arc (Fin n)}

theorem last_safe {a b : Notices n} (hp : P x = P' x) (h : a x = b x) :
    Safe (P x) x (lastSlot a) (lastSlot b) (acknowledge P a x = acknowledge P' b x) := by
  refine fixed_out (fun y => by simp [lastSlot,h]) ?_
  intro r
  funext y
  by_cases hy : y ∈ P x
  · have eq : a y x = b y x := by simpa [lastSlot] using r y hy
    simp [acknowledge,←hp,h,eq]
  · simp [acknowledge,←hp,hy]

def bfsLines (net : Inputs n) (c j : Nat) (S : Finset (Fin n)) : Lines n :=
  fun x _ => baseSlots net c j S x

theorem bfs_fixed (hn : 2 ≤ n) (net : Inputs n) (c j : Nat) (S : Finset (Fin n)) :
    Fixed (bfsLines net c j S) j := fun u _ => (base_ok hn net c j S u).1

theorem all₂_safe {z : Tape₂ n m c σ} {z' : Tape₂ n m' c σ}
    (hn : 2 ≤ n) (hs : 0 < σ) (hsn : σ ≤ n) (D : Nat)
    (hp : P x=P' x) (ht : distribute (ordered edge) z.1 x=distribute (ordered edge') z'.1 x)
    (hsx : x ∈ S ↔ x ∈ S') (hr : x ∈ roots z.2.1 ↔ x ∈ roots z'.2.1)
    (hw : privateWord z.2.2 x = privateWord z'.2.2 x) :
    Safe (P x) x (all₂ P edge D S z) (all₂ P' edge' D S' z')
      (acknowledge P (PortExecution.outputs₂ P edge c (pipeline n σ D 2) S z) x =
       acknowledge P' (PortExecution.outputs₂ P' edge' c (pipeline n σ D 2) S' z') x) := by
  let t := distribute (ordered edge) z.1
  let t' := distribute (ordered edge') z'.1
  let M := setup P t
  let M' := setup P' t'
  let U := S ∪ roots z.2.1
  let U' := S' ∪ roots z'.2.1
  let j := pipeline n σ D 2
  let L := target n c (root n σ 2)
  have he : x ∈ U ↔ x ∈ U' := by simp only [U,U',Finset.mem_union,hsx,hr]
  have limit := wire_limit hn (delay_small hn hs hsn (show L ≤ n+1 from min_le_right ..)) c
  have ih := intro_safe hp ht
  have il : Fixed (introSlot t) 1 := fun _ _ => rfl
  have ir : Fixed (introSlot t') 1 := fun _ _ => rfl
  have hf := setup_fits P t x
  have a := bfs_fixed hn M c j S
  have a' := bfs_fixed hn M' c j S'
  have b := bfs_fixed hn M c j U
  have b' := bfs_fixed hn M' c j U'
  have st := ih.next il ir (fun e =>
    (bfs_safe e hf hsx c j).next a a' (fun _ => bfs_safe e hf he c j))
  have first := il.cat (a.cat b)
  have first' := ir.cat (a'.cat b')
  let k := roundsLog n c
  have mid := st.next first first' (fun r => delay_safe hn limit hp r.2.1 r.1 hf hw k)
  have f := first.cat (B:=delayed P (live M (distanceSize n (c+5)) S j) M
    (distanceSize n (c+5)) σ L k z.2.2) (fun u v => (delayed_ok hn limit ..).1)
  have f' := first'.cat (B:=delayed P' (live M' (distanceSize n (c+5)) S' j) M'
    (distanceSize n (c+5)) σ L k z'.2.2) (fun u v => (delayed_ok hn limit ..).1)
  have out := mid.next f f' (fun r =>
    last_safe (a:=PortExecution.outputs₂ P edge c j S z)
      (b:=PortExecution.outputs₂ P' edge' c j S' z') hp (by
        funext y
        simp only [PortExecution.outputs₂,PortExecution.notices₂,merge,baseNote]
        exact congrArg₂ Bool.or (congrArg (fun row => decide (y ∈ parents row)) r.1.2.2)
          (congrFun r.2 y)))
  exact out.weaken And.right
#print axioms all₂_safe
end CheckTemporal
