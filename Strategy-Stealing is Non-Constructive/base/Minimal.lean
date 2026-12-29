import Repair

namespace Steal.Family.Iso
variable {X : Type} {E F : Goal X}
abbrev one (x : X) := put nil x
abbrev two (x y : X) := put (one x) y

theorem single (e : Iso E F) (x : X) : wins E (one (e.q x)) ↔ wins F (one x) := by
  have eq : e.image (one (e.q x)) = one x := by
    funext i
    have iff : e.q i = e.q x ↔ i = x :=
      ⟨fun h => by rw [← e.right i, h, e.right],congrArg e.q⟩
    simp [one,image,put,nil,iff]
  rw [e.forward,eq]

theorem double (e : Iso E F) (x y : X) :
    wins E (two (e.q x) (e.q y)) ↔ wins F (two x y) := by
  have eq : e.image (two (e.q x) (e.q y)) = two x y := by
    funext i
    have iff (x : X) : e.q i = e.q x ↔ i = x :=
      ⟨fun h => by rw [← e.right i, h, e.right],congrArg e.q⟩
    simp [two,one,image,put,nil,iff]
  rw [e.forward,eq]

/-- Unless the empty hand wins, a Second strategy has to cover every opening. -/
def AllReplies (E F : Goal X) := ∀ i, Force (wins F) (wins E) true nil (one i)

theorem respond (h : AllReplies E F) (initial : ¬ wins F nil) (x : X) :
    ∃ y, y ≠ x ∧ Force (wins F) (wins E) false (one y) (one x) := by
  cases h x with
  | done v _ => contradiction
  | @play _ _ y _ f k => exact ⟨y,fun eq => f.2 (.inl eq),k⟩

/-- Second cannot have a winning singleton or a pair of winning pairs
    meeting at a point. First would start at the preimage of the point. -/
theorem matching (e : Iso E F) (h : AllReplies E F) (initial : ¬ wins F nil)
    (x : X) : ¬ wins F (one x) ∧
      ∃ b, ∀ y, y ≠ x → wins F (two x y) → y = b := by
  refine ⟨fun w => (h (e.q x)).clear ((e.single x).mpr w),?_⟩
  obtain ⟨k,_,g⟩ := respond h initial (e.q x)
  refine ⟨e.p k,?_⟩
  intro y ne w
  cases g with
  | done a _ => exact False.elim ((h (e.q k)).clear ((e.single k).mpr a))
  | wait _ _ next =>
    apply Classical.byContradiction
    intro ny
    have f : Free (one (e.q x)) (one k) (e.q y) := by
      constructor
      · simp [one,put,nil]
        intro eq
        exact ne (by rw [← e.right y,eq,e.right])
      · simp [one,put,nil]
        intro eq
        exact ny (by rw [← e.right y,eq])
    exact (next _ f).clear ((e.double x y).mpr w)

theorem afterBlock {x y z : X}
    (xy : x ≠ y) (zfree : Free (one x) (one y) z)
    (singleLoss : ¬ wins F (one y))
    (blocked : ∀ w, Free (one y) (two x z) w → ¬ wins F (two y w))
    (g : Force (wins F) (wins E) true (one y) (two x z))
    (xs : List X) (c : Covers xs) : 6 ≤ xs.length := by
  cases g with
  | done v _ => contradiction
  | @play _ _ w _ wf k =>
    have no := blocked w wf
    cases k with
    | done v _ => contradiction
    | wait _ live next =>
      obtain ⟨u,uf⟩ := live
      cases next u uf with
      | done v _ => contradiction
      | @play _ _ v _ vf _ =>
        have dist : [v,u,w,z,x,y].Nodup := by
          simp [Free,two,one,put,nil] at vf uf wf zfree
          simp [xy]; grind
        exact dist.length_le_of_subset (fun i _ => c i)

theorem atLeastSix (e : Iso E F) (xs : List X) (c : Covers xs)
    (g : Force (wins F) (wins E) false nil nil) : 6 ≤ xs.length := by
  cases g with
  | done h n => exact False.elim (n ((e.forward nil).mpr h))
  | wait n live next =>
    have initial : ¬ wins F nil := fun w => n ((e.forward nil).mpr w)
    have h : AllReplies E F := fun i => next i ⟨id,id⟩
    obtain ⟨x,_⟩ := live
    obtain ⟨y,ne,k⟩ := respond h initial x
    obtain ⟨loss,b,unique⟩ := e.matching h initial y
    cases k with
    | done v _ => contradiction
    | wait _ live2 next2 =>
      obtain ⟨z,f,block⟩ : ∃ z, Free (one x) (one y) z ∧
          (Free (one x) (one y) b → z = b) := by
        by_cases fb : Free (one x) (one y) b
        · exact ⟨b,fb,fun _ => rfl⟩
        obtain ⟨z,f⟩ := live2
        exact ⟨z,f,fun a => (fb a).elim⟩
      refine afterBlock (Ne.symm ne) f loss ?_ (next2 z f) xs c
      intro w wf a
      have eq := unique w (fun t => wf.1 (.inl t)) a
      subst w
      exact wf.2 (.inl (block ⟨fun p => wf.2 (.inr p),wf.1⟩).symm)

end Steal.Family.Iso

namespace Steal.Six
theorem sharp :
    (∀ {X : Type} {E F : Goal X}, Family.Iso E F → ∀ xs : List X, Covers xs →
      Force (Family.wins F) (Family.wins E) false nil nil → 6 ≤ xs.length) ∧
    (List.finRange 6).length = 6 ∧ Covers (List.finRange 6) ∧
    Nonempty (Family.Iso A.accept B.accept) ∧ DrawFree A.wins B.wins ∧
    Force B.wins A.wins false nil nil :=
  ⟨fun e => e.atLeastSix,by simp,List.mem_finRange,⟨printed⟩,drawFree,secondWins⟩
end Steal.Six
