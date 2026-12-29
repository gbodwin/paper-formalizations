import BatchWork
namespace GraphRegularity.Gate.Batch
open Machine PositiveSelector NotesBridge SelectorRun
variable {n b s : ℕ} {A : QMat n} {d : Fin n → ℕ} {F : Pack.Port} {L : DenseOptimizer n}
def init (b : ℕ) (A : QMat n) (d : Fin n → ℕ) : Frame :=
  ⟨n,W d,2*n,Pack.mem A d (Pack.Wd n (b+W d)),Pack.grid n,[],[],0⟩
def oneTime (n B s : ℕ) :=
  let w := Pack.Wd n B
  let m := (2*n+n^2+1)*(s+1+1)
  Pack.cost n B + 1 + 1 + 1 + (packet n w+1) + (Level.time n s+1+1) + 1 +
    (m+1) + (2*n*(2*n+1)+1)
theorem answerSize (o : Option (LP.Var n → ℚ)) (s : ℕ) :
    ((Level.Reply.received (s+1) o).getD []).length ≤ (2*n+n^2+1)*(s+1+1) := by
  cases o <;> simp [Level.Reply.received,(SelectorRun.dimensions n).1]
  apply le_of_eq;ring
def query (x y : ℕ) (i j : Fin n) : Guess n := ⟨x+1,y+1,i,j⟩
def bitsFor (L : DenseOptimizer n) (A : QMat n) (d : Fin n → ℕ) (g : Guess n) :=
  Level.masks (branch (LP.adapter (asLP L)) A d g)
theorem call (h : LP.Input A b) (hf : Pack.Responds F L (Pack.Wd n (b+W d)) s)
    (hs : LP.OutputBound (asLP L) (b+2*W d+1) s)
    (x y : ℕ) (i j : Fin n) (hg : query x y i j ∈ requests d) :
    Writes (job F) (oneTime n (b+W d) s) (init b A d) [j.val,i.val,y,x]
      (bitsFor L A d (query x y i j)) 1 := by
  intro a c
  let g := query x y i j
  let f := {init b A d with pos:=[j.val,i.val,y,x],out:=a,calls:=c}
  let f' := {f with calls:=c+1}
  let p := Pack.payload (Pack.Wd n (b+W d)) A d g
  let r := asLP L (LP.program A d g)
  let o := Level.Reply.received (s+1) r
  let z := bitsFor L A d g
  have t := (Pack.machine h hg).lift (g:=next (job F)) (fun u => .run (.build (W d) (2*n) c a u))
    (by intro v w e; rw [next];simp only [job,e])
  have u : Within (next (job F)) (Pack.cost n (b+W d)+1+1+1)
      (.run (.init f)) (.run (.drain f' p o)) := by
    have e : F p = o := Pack.exactReply hf h hg
    exact ((Within.cons (f:=next (job F)) (x:=Task.run (Job.init f)) rfl t).trans
      (.one (y:=Task.run (Job.send f p)) rfl)).trans (.one (y:=Task.run (Job.drain f' p o)) (by rw [← e];rfl))
  have v := drain F f' p o
  rw [show p.length = packet n (Pack.Wd n (b+W d)) from packetSize _ _ _ _] at v
  have l := (Within.fromRun (Level.Reply.extract h hs hg)).lift (g:=next (job F))
    (fun u => .run (.extract {f' with twice:=0} u)) (by intro a b e;rw [next];simp only [job,e])
  have t₁ := erase F f' (o.getD []) z
  have t₂ := push F f' z
  have len : z.length ≤ 2*n*(2*n+1) := by
    obtain ⟨e,_,e'⟩ := one_ok (LP.adapter (asLP L)) A d g
    rw [e] at e'
    unfold z bitsFor
    rw [Rank.sizeList]
    exact Nat.mul_le_mul_right _ e'
  exact (((((u.trans v).trans l).trans (.one rfl)).trans
    (t₁.mono (Nat.succ_le_succ (answerSize r s)))).trans (t₂.mono (Nat.succ_le_succ len)))
end GraphRegularity.Gate.Batch
