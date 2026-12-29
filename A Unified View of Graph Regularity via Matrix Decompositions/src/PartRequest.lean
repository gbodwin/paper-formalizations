import PartWorker
namespace GraphRegularity.Gate.Trial.Partition.Linear
open Machine Addr Cost PositiveSelector NotesBridge SelectorRun Batch
variable {n b s U : ℕ} {A : QMat n} {d : Fin n → ℕ} {L : DenseOptimizer n}
variable {F : Solver}
theorem call (h : LP.Input A b) (hf : Accept F L A d (Pack.Wd n (b+W d)) s U)
    (hs : LP.OutputBound (asLP L) (b+2*W d+1) s)
    (x y : ℕ) (i j : Fin n) (hg : Batch.query x y i j ∈ requests d) :
    Writes (worker F) (oneTime n (b+W d) s + U + 1) (Batch.init b A d) [j.val,i.val,y,x]
      (bitsFor L A d (Batch.query x y i j)) 1 := by
  intro a c
  let g := Batch.query x y i j
  let f := {Batch.init b A d with pos:=[j.val,i.val,y,x],out:=a,calls:=c}
  let f' := {f with calls:=c+1}
  let p := Pack.payload (Pack.Wd n (b+W d)) A d g
  let r := asLP L (LP.program A d g)
  let o := Level.Reply.received (s+1) r
  let z := bitsFor L A d g
  have t := (Pack.machine h hg).lift (g:=Batch.next (worker F)) (fun u => .run (.build (W d) (2*n) c a u))
    (by intro v w e; rw [Batch.next];simp only [worker,e])
  have u : Within (Batch.next (worker F)) (Pack.cost n (b+W d)+1+1+1+U+1)
      (.run (.init f)) (.run (.drain f' p o)) := by
    have e : F.Runs U p (p,o) := hf g hg
    obtain ⟨y,v,r,z⟩ := e
    have k := v.lift (g:=Batch.next (worker F)) (fun x => .run (.busy f' x))
      (by intro i j e; rw [Batch.next]; simp only [worker,e])
    exact ((((Within.cons (f:=Batch.next (worker F)) (x:=Batch.Task.run (Flow.init f)) rfl t).trans
      (.one (y:=Batch.Task.run (Flow.send f p)) rfl)).trans (.one rfl)).trans k).trans
      (.one (by rw [Batch.next];simp only [worker,r,z]))
  have v := Linear.drain F f' p o
  rw [show p.length = packet n (Pack.Wd n (b+W d)) from packetSize _ _ _ _] at v
  have l := (Within.fromRun (Level.Reply.extract h hs hg)).lift (g:=Batch.next (worker F))
    (fun u => .run (.extract {f' with twice:=0} u)) (by intro a b e;rw [Batch.next];simp only [worker,e])
  have t₁ := Linear.erase F f' (o.getD []) z
  have t₂ := Linear.push F f' z
  have len : z.length ≤ 2*n*(2*n+1) := by
    obtain ⟨e,_,e'⟩ := one_ok (LP.adapter (asLP L)) A d g
    rw [e] at e'
    unfold z bitsFor
    rw [Rank.sizeList]
    exact Nat.mul_le_mul_right _ e'
  unfold Executes oneTime
  dsimp only
  rw [show Pack.cost n (b+W d) + 1 + 1 + 1 + (packet n (Pack.Wd n (b+W d))+1) + (Level.time n s+1+1) + 1 + ((2*n+n^2+1)*(s+1+1)+1) + (2*n*(2*n+1)+1) + U + 1 = Pack.cost n (b+W d) + 1 + 1 + 1 + U + 1 + (packet n (Pack.Wd n (b+W d))+1) + (Level.time n s+1+1) + 1 + ((2*n+n^2+1)*(s+1+1)+1) + (2*n*(2*n+1)+1) by omega]
  exact (((((u.trans v).trans l).trans (.one rfl)).trans
    (t₁.mono (Nat.succ_le_succ (answerSize r s)))).trans (t₂.mono (Nat.succ_le_succ len)))

def driver (F : Solver) := loop true (loop true (loop false (loop false (worker F))))
def cycles (n b s w U : ℕ) := Batch.time w (Batch.time w (Batch.time n (Batch.time n (oneTime n (b+w) s+U+1))))
theorem batch (h : LP.Input A b) (hf : Accept F L A d (Pack.Wd n (b+W d)) s U)
    (hs : LP.OutputBound (asLP L) (b+2*W d+1) s) :
    Writes (driver F) (cycles n b s (W d) U) (Batch.init b A d) []
      (Level.masks (PositiveSelector.pool (LP.adapter (asLP L)) A d)) ((W d)^2*n^2) := by
  rw [Batch.order,show (W d)^2*n^2 = W d*(W d*(n*(n*1))) by ring]
  apply Batch.cycle (f:=Batch.init b A d) (m:=W d) true _ _ rfl
  intro x
  apply Batch.cycle (f:=Batch.init b A d) (m:=W d) true _ _ rfl
  intro y
  apply Batch.cycle (f:=Batch.init b A d) (m:=n) false _ _ rfl
  intro i
  apply Batch.cycle (f:=Batch.init b A d) (m:=n) false _ _ rfl
  intro j
  exact Linear.call h hf hs _ _ _ _ (Batch.member d x y i j)
end GraphRegularity.Gate.Trial.Partition.Linear
