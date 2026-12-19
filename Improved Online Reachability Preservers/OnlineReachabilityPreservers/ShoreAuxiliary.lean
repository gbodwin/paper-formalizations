import OnlineReachabilityPreservers.ShoreSpacing

/-! Keep track of the four paths supporting a diagonal away from its
carrier. They can be named before passing back to the initial marking. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Shore
open Finset Comparison LastArc
local notation "Before" => SourceAudit.BeforeIn
variable {n p W g : ℕ} {src rows out : Family n p} {i : Fin p} {w x y v : Fin n}

def onRows (rows : Family n p) (i : Fin p) (S : Finset (Fin p)) : Family n p :=
  fun j => if j = i ∨ j ∈ S then rows j else []

def ActiveRows (out : Family n p) (i : Fin p) (S : Finset (Fin p)) :=
  i ∉ S ∧ S.card ≤ 4 ∧ ∀ j ∈ S, out j ≠ []

theorem Corners.support (e : Corners src out W i w x y v)
    (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (out i).Sublist (rows i)) :
    ∃ S, ActiveRows out i S ∧ Corners src (onRows rows i S) W i w x y v := by
  obtain ⟨j,a,b,c,z,u,t,⟨bc,bi,ci,_,_⟩,six,yz,xz,vu,uw,yv,wx,h,k⟩ := e
  let S : Finset (Fin p) := {j,a,b,c}
  have up {r s d} (step : Before out r s d) (m : r = i ∨ r ∈ S) :
      Before (onRows rows i S) r s d := by
    have old : Before rows r s d := listBefore_of_sublist (ss r) (sub r) step
    unfold SourceAudit.BeforeIn onRows
    simp only [m,ite_true]
    exact old
  have last := up yz.1 (.inr (by simp [S]))
  have direct := up xz.1 (.inr (by simp [S]))
  have first := up vu.1 (.inr (by simp [S]))
  have second := up uw.1 (.inr (by simp [S]))
  refine ⟨S,⟨?_,?_,?_⟩,j,a,b,c,z,u,⟨t.ij,t.ai,t.aj,up t.first (.inl rfl),last,direct⟩,
    ⟨bc,bi,ci,first,second⟩,six,⟨last,yz.2⟩,⟨direct,xz.2⟩,⟨first,vu.2⟩,
    ⟨second,uw.2⟩,up yv (.inl rfl),up wx (.inl rfl),h,k⟩
  · simp [S,t.ij,t.ai.symm,bi.symm,ci.symm]
  · exact (card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans
      (Nat.succ_le_succ ((card_insert_le ..).trans (by simp)))))
  intro r hr
  simp only [S,mem_insert,mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact List.ne_nil_of_mem yz.1.1
  · exact List.ne_nil_of_mem xz.1.1
  · exact List.ne_nil_of_mem vu.1.1
  exact List.ne_nil_of_mem uw.1.1

def Using (src rows : Family n p) (W g : ℕ) (i : Fin p)
    (x y : Fin n) (S : Finset (Fin p)) :=
  i ∉ S ∧ S.card ≤ 4 ∧ Across src (onRows rows i S) W g i x y

theorem Across.support (e : Across src out W g i x y)
    (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (out i).Sublist (rows i)) :
    ∃ S, Using src rows W g i x y S ∧ ∀ j ∈ S, out j ≠ [] := by
  rcases e.1.2 with ⟨s,⟨w,z,h⟩,bound⟩ | ⟨s,⟨z,v,h⟩,bound⟩
  · obtain ⟨S,⟨off,sz,active⟩,lift⟩ := h.support ss sub
    exact ⟨S,⟨off,sz,⟨e.1.1,.inl ⟨s,⟨w,z,lift⟩,bound⟩⟩,e.2⟩,active⟩
  obtain ⟨S,⟨off,sz,active⟩,lift⟩ := h.support ss sub
  exact ⟨S,⟨off,sz,⟨e.1.1,.inr ⟨s,⟨z,v,lift⟩,bound⟩⟩,e.2⟩,active⟩

end OnlineReachabilityPreservers.Shore
