import BatchCall
namespace GraphRegularity.Gate.Batch
open Machine PositiveSelector NotesBridge SelectorRun
variable {n b s : ℕ} {A : QMat n} {d : Fin n → ℕ} {F : Pack.Port} {L : DenseOptimizer n}
theorem range (m : ℕ) :
    List.range' 1 m = (List.finRange m).map (fun i => i.val+1) := by
  apply List.ext_getElem
  · simp
  · intro i h k
    simp [add_comm]
theorem member (d : Fin n → ℕ) (x y : Fin (W d)) (i j : Fin n) :
    query x.val y.val i j ∈ requests d := by
  unfold requests
  apply List.mem_map.mpr
  refine ⟨((x.val+1,y.val+1),(i,j)),?_,rfl⟩
  rw [List.mem_product,List.mem_product,List.mem_product]
  exact ⟨⟨List.mem_range'.mpr ⟨x.val,x.isLt,by omega⟩,List.mem_range'.mpr ⟨y.val,y.isLt,by omega⟩⟩,
    by simp⟩
def streams (L : DenseOptimizer n) (A : QMat n) (d : Fin n → ℕ) :=
  (List.finRange (W d)).flatMap fun x => (List.finRange (W d)).flatMap fun y =>
    (List.finRange n).flatMap fun i => (List.finRange n).flatMap fun j =>
      bitsFor L A d (query x.val y.val i j)
theorem order (L : DenseOptimizer n) (A : QMat n) (d : Fin n → ℕ) :
    Level.masks (PositiveSelector.pool (LP.adapter (asLP L)) A d) = streams L A d := by
  simp only [Level.masks,PositiveSelector.pool,requests,Pack.product,range,
    List.flatMap_map,List.flatMap_assoc,List.map_flatMap,streams,bitsFor,query]
def driver (F : Pack.Port) := loop true (loop true (loop false (loop false (job F))))
def allowance (n b s w : ℕ) := time w (time w (time n (time n (oneTime n (b+w) s))))
theorem batch (h : LP.Input A b) (hf : Pack.Responds F L (Pack.Wd n (b+W d)) s)
    (hs : LP.OutputBound (asLP L) (b+2*W d+1) s) :
    Writes (driver F) (allowance n b s (W d)) (init b A d) []
      (Level.masks (PositiveSelector.pool (LP.adapter (asLP L)) A d)) ((W d)^2*n^2) := by
  rw [order,show (W d)^2*n^2 = W d*(W d*(n*(n*1))) by ring]
  apply cycle (f:=init b A d) (m:=W d) true _ _ rfl
  intro x
  apply cycle (f:=init b A d) (m:=W d) true _ _ rfl
  intro y
  apply cycle (f:=init b A d) (m:=n) false _ _ rfl
  intro i
  apply cycle (f:=init b A d) (m:=n) false _ _ rfl
  intro j
  exact call h hf hs _ _ _ _ (member d x y i j)
end GraphRegularity.Gate.Batch
