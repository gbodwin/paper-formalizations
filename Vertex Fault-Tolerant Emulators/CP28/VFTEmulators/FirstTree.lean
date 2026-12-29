import VFTEmulators.SelectionBound
namespace VFTEmulators.Selective
open Finset Live Length VFTEmulators.Inter Chrono
open scoped Classical ENNReal
noncomputable section
variable {V B : Type} [DecidableEq V] [Fintype V] [DecidableEq B]
  {k d f : ℕ} {S : Graph V} {p : Word B} (D : View B S k) (τ : ℕ)
  {x y : B} {G : Graph V} {W : Sym2 V → ℝ≥0∞} {H : Sym2 B → Graph V}

omit [Fintype V] [DecidableEq B] [DecidableEq V] in
theorem alternate (t : Travel D.G x p y) (n : p.Nodup) (z : Zig D.rank p)
    (ne : p ≠ []) : ∃ e, Alternates D.G D.rank p.length e x p := by
  induction t with
  | nil => contradiction
  | @cons x a b p h t ih =>
    cases p with
    | nil =>
      rw [Sym2.eq_swap]
      exact ⟨_,.one h.rev⟩
    | cons e l =>
      have tail : Zig D.rank (e::l) := fun c u v r eq =>
        z (s(x,a)::c) u v r (congrArg (List.cons _) eq)
      obtain ⟨q,g⟩ := ih (List.nodup_cons.mp n).2 tail (by simp)
      have order := z [] s(x,a) e l rfl
      have out := (List.nodup_cons.mp n).1
      rw [Sym2.eq_swap (a := x) (b := a)] at order out ⊢
      exact ⟨q,.more g h.rev out order⟩

def exclusions (e : Sym2 B) (i : Fin k) :=
  (psi D τ i.val e).biUnion fun uv => (rejected D τ i.val e uv).image (support D.π)

theorem admit_piece (record : GreedyRecord D.G D.π D.rank D.F f k G W H)
    (c : Candidate D.G D.π D.rank D.F k p)
    (t : Travel D.G x p y) (clear : Record.clearOf D.π (exclusions D τ) p) :
    p ∈ chosen D τ p.length (D.π x,D.π y) := by
  generalize hn : p.length = N
  induction N using Nat.strong_induction_on generalizing p x y with
  | h N ih =>
    subst N
    by_cases empty : p = []
    · subst p;rw [t.empty];simp [chosen]
    obtain ⟨e,top⟩ := maximum D p empty
    obtain ⟨l,r,rfl⟩ := List.append_of_mem top.1
    obtain ⟨u,v,tl,eq,_,tr⟩ := t.splitAt
    obtain ⟨cl,cr⟩ := c.children top.2
    have ll : l <:+: l ++ e :: r := (List.prefix_append ..).isInfix
    have rr : r <:+: l ++ e :: r := ⟨l++[e],[],by simp⟩
    have left := ih l.length (by simp) (p := l) cl tl (fun _ m => clear _ (m.trans ll)) rfl
    have right := ih r.length (by simp;omega) (p := r) cr tr (fun _ m => clear _ (m.trans rr)) rfl
    obtain ⟨len,n,z,_,inside,avoid⟩ := c.info
    let j := l.length+r.length
    have size : (l ++ e::r).length = j+1 := by simp [j,add_assoc]
    have ismem := inside e top.1
    have h : l ++ e::r ∈ Chrono.fresh D τ j e (D.π x,D.π y) := by
      rw [Chrono.fresh,now D τ ismem]
      refine mem_filter.mpr ⟨?_,?_,⟨x,y,t,rfl⟩,top⟩
      · obtain ⟨o,dir⟩ := dir_pair u v
        rw [← eq] at dir
        let i : Fin (j+1) := ⟨r.length,by unfold j;omega⟩
        refine mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr ⟨o,mem_univ _,?_⟩⟩
        have ok : j = 0 ∨ i.val%2 = 1 := by
          by_cases h : j = 0
          · exact Or.inl h
          exact Or.inr (z.position top.2 (by omega))
        unfold splice
        rw [ite_eq_left ok,dir]
        simp only [show j-i.val = l.length by simp [j,i]]
        exact mem_image.mpr ⟨(l,r),mem_product.mpr ⟨left,right⟩,rfl⟩
      rw [← size]
      obtain ⟨a,al⟩ := alternate D t n z empty
      exact ⟨⟨a,x,al⟩,c.simple empty record D.inj,avoid⟩
    rw [size]
    by_contra no
    let i : Fin k := ⟨j,by omega⟩
    apply clear _ (List.infix_refl _) e top.1 i
    have m : (D.π x,D.π y) ∈ psi D τ j e := mem_filter.mpr ⟨mem_univ _,_,h⟩
    exact mem_biUnion.mpr ⟨_,m,mem_image.mpr ⟨_,mem_sdiff.mpr ⟨h,no⟩,rfl⟩⟩
end
end VFTEmulators.Selective
