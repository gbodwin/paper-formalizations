import VFTEmulators.QuotaAvoid
namespace VFTEmulators.Aggregate
open Finset Live VFTEmulators.Inter Chrono
open scoped Classical ENNReal
noncomputable section
variable {V B : Type} [DecidableEq V] [DecidableEq B]
  {k d f b L j τ : ℕ} {S : Graph V} (D : View B S k)
  {G : Graph V} {W : Sym2 V → ℝ≥0∞} {H : Sym2 B → Graph V}
  {P : Sym2 B → Fin k → Finset (Finset V)}

variable [Fintype V] [Fintype B] {x y : B} {p : Word B}
theorem keepPiece (record : GreedyRecord D.G D.π D.rank D.F f k G W H)
    (c : Candidate D.G D.π D.rank D.F k p)
    (t : Travel D.G x p y) (cert : screened D P p) (clear : Record.clearOf D.π (combined D P τ) p) :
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
    obtain ⟨sl,sr⟩ := descend D cert top
    have ll : l <:+: l ++ e :: r := (List.prefix_append ..).isInfix
    have rr : r <:+: l ++ e :: r := ⟨l++[e],[],by simp⟩
    have left := ih l.length (by simp) (p := l) cl tl sl (fun _ m => clear _ (m.trans ll)) rfl
    have right := ih r.length (by simp;omega) (p := r) cr tr sr (fun _ m => clear _ (m.trans rr)) rfl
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
      obtain ⟨a,al⟩ := Selective.alternate D t n z empty
      exact ⟨⟨a,x,al⟩,c.simple empty record D.inj,avoid⟩
    rw [size]
    exact prevent D ⟨j,by omega⟩ h cert clear top

theorem root (record : GreedyRecord D.G D.π D.rank D.F f k G W H)
    (sal : SALA D.G D.π D.rank D.F k p)
    (clear : Record.clearOf D.π (combined D P τ) p) :
    ∃ uv, endsAt D.G D.π p uv ∧ p ∈ chosen D τ k uv := by
  have only : Record.clearOf D.π P p :=
    fun l h e m i g => clear l h e m i (mem_union_left _ g)
  have guard : screened D P p := fun _ => ⟨0,rfl,[],[],rfl,by simpa,by simpa⟩
  obtain ⟨e,x,a⟩ := sal.1
  obtain ⟨y,g⟩ := from_alternating a
  refine ⟨_,⟨x,y,g,rfl⟩,?_⟩
  exact (alternating_info a).1 ▸ keepPiece D record ⟨_,sal,.root⟩ g guard clear
end
end VFTEmulators.Aggregate
