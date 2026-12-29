import GraphControl
namespace GraphRegularity.Gate.GraphOut
open Addr Machine Occ.Word Cost
variable {n b w : ℕ} {e : Env} {d : Data n} {P : Occ.Part (Fin n)}
open Occ.Stack (encodePart)
variable {α : Type} (o : Weak.Port α) [NeZero n] {A : MatrixQ n} {δ C ε : ℚ}
theorem trivial (h : WL.Sized b A) (hp : Bits b (δ:ℝ)) (k : ℕ) (t d : Store) (a : Rows) :
    let w := Weak.width n b
    saved o (time n w)
      (.run (.trivial n k t (memory w (seed A δ)) (encodePart (Occ.first (Fin n))) a d))
      w (Occ.empty (Fin n)) := by
  intro w
  let p := Occ.first (Fin n)
  let m := memory w (seed A δ)
  let z : Scratch := ⟨k,t,[],a,d⟩
  have l := Weak.roomInput n b
  have u := finalT o (d:=seed A δ) .empty (h.mono l) (fun _ => hp.mono l) p false (encodePart p) z
  refine ⟨false,z,m,[],.cons rfl (u.mono ?_)⟩
  exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)
omit [NeZero n] in
theorem single (h : WL.Sized b A) (hp : Bits b (δ:ℝ)) (t d : Store) (a v : Rows) :
    let w := Weak.width n b
    saved o (time n w) (.run (.singletons n t (memory w (seed A δ)) a v d))
      w (Occ.identityGraph (Equiv.refl _) A) := by
  intro w
  let p := Occ.discrete (Equiv.refl (Fin n))
  let m := memory w (seed A δ)
  let z : Scratch := ⟨0,t,a,v,d⟩
  have l := Weak.roomInput n b
  have q := (Select.Diagonal.generate n).lift (g:=step o) (.diag m z)
    (by intro i j e;simp only [step,e])
  have u := finalT o (d:=seed A δ) .single (h.mono l) (fun _ => hp.mono l) p true
    (Pack.grid n) {z with k:=2*n}
  refine ⟨true,{z with k:=2*n},m,[],?_⟩
  change Within (step o) _ _ (.done n true (labels true (Occ.discrete (Equiv.refl (Fin n)))) _ _ _ _)
  rw [disc]
  refine .cons rfl (((q.trans (.one (y:=.work true (Pack.grid n) {z with k:=2*n}
    (start n .single m [])) rfl)).trans u).mono ?_)
  exact Nat.add_le_add_left (Nat.le_add_left _ _) _
theorem active (h : WL.Sized b A) (hp : Bits b (δ:ℝ)) (t d : Store) (a : Rows)
    (P : Occ.Part (Fin n)) :
    let w := Weak.width n b
    let x := weighted A δ
    saved o (time n w) (.run (.active t (.done n (memory w x) a (encodePart P) d)))
      w ⟨P,x.u,value .active x P,0,0⟩ := by
  intro w x
  let p := encodePart P
  let m := memory w x
  let z : Scratch := ⟨0,t,a,[],d⟩
  have u := finalT o .active (d:=x) (h.mono (Weak.roomInput n b))
    ((nodeBits h hp).mono (Weak.roomNode n b)) P false p z
  have g := (Grid.gridT m P).lift (g:=step o) (.grid z p) (by intro i j e;simp only [step,e])
  have c := (Within.exactT (Copy.clone p)).mono
    (show Copy.time p.length ≤ Copy.time (n*(n+1)) by
      have h : p.length ≤ n*(n+1) := Feed.small P
      unfold Copy.time;gcongr)
  have j := c.lift (g:=step o) (.clone n m z) (by intro i j e;simp only [step,e])
  refine ⟨false,z,m,eqGrid P, .cons rfl (Within.mono ?_ (Nat.le_add_left _ _))⟩
  exact ((j.trans (.one (y:=.grid z p (initial n m p)) rfl)).trans (g.trans
    (.one (y:=.work false p z (start n .active m (eqGrid P))) rfl))).trans u
end GraphRegularity.Gate.GraphOut
