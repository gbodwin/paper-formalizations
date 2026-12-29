import Directed.RouteFund
namespace Directed.Routes
open Finset Potential
variable {V : Type} [Fintype V] [LinearOrder V] {G : V → V → Prop} [DecidableRel G]
    {U : Finset V} {a b : V} {B : ℚ} {f : V × V → ℚ} {R : ℚ} {x : V → ℚ}

def links (b : V) : List V → Finset (V × V)
  | [] => ∅
  | i::l => insert (i,l.headD b) (links b l)

omit [Fintype V] in
theorem leaves {l : List V} {i j : V} (p : (i,j) ∈ links b l) : i ∈ l := by
  induction l with
  | nil => simp [links] at p
  | cons t l ih =>
    rw [links,mem_insert] at p
    rcases p with e|e
    · exact List.mem_cons.mpr (.inl (congrArg Prod.fst e))
    exact List.mem_cons.mpr (.inr (ih e))

omit [Fintype V] in
theorem total {l : List V} (h : l.Nodup) (x d : V → ℚ) :
    (∑ e ∈ links b l, toll x e) = ∑ i ∈ l.toFinset, x i ∧
    (∑ e ∈ links b l, delta d e) = d b - d (l.headD b) := by
  induction l with
  | nil => simp [links,List.headD]
  | cons i l ih =>
    obtain ⟨u,v⟩ := List.nodup_cons.mp h
    have e : (i,l.headD b) ∉ links b l := fun q => u (leaves q)
    rw [links,sum_insert e,sum_insert e,List.toFinset_cons,sum_insert (by simpa using u),
      (ih v).1,(ih v).2]
    exact ⟨rfl,by simp [delta,List.headD]⟩

omit [DecidableRel G] in
theorem trace {i : V} {l : List V} (h : Fund G U a b f R)
    (p : Trace (support G a f) i b l) (z : a ∉ l) (zb : b ∉ l) :
    Trace G i b l ∧ (∀ k ∈ l, k ∈ U) ∧
    (∀ e ∈ links b l, 0 < f e) ∧
    (i = a → l.headD b = a ∨ G a (l.headD b)) ∧
    (i ≠ a → l ≠ [] ∨ i ≠ b → 0 < f (i,l.headD b)) := by
  have orig {i j} (e : support G a f i j) : G i j :=
    e.elim And.right fun q => (h.arc i j q.2).2
  have pos {i j} (e : support G a f i j) (m : i ≠ a) : 0 < f (i,j) :=
    e.elim (fun q => (m q.1).elim) And.right
  induction p with
  | stay => simp [links,List.headD,Trace.stay]; exact fun h => .inl h
  | edge e =>
    refine ⟨.edge (orig e),by simp,by simp [links],?_,fun m _ => pos e m⟩
    rintro rfl
    exact .inr (orig e)
  | @step i b j l e t ih =>
    simp only [List.mem_cons,not_or] at z zb
    obtain ⟨ne,n⟩ := z
    obtain ⟨p,v,q,_,y⟩ := ih h n zb.2
    have edge : 0 < f (j,l.headD b) := y (Ne.symm ne) (by
      by_cases w : l = []
      · exact .inr (by intro g; exact zb.1 g.symm)
      exact .inl w)
    refine ⟨.step (orig e) p,?_,?_,?_,fun m _ => pos e m⟩
    · simp only [List.forall_mem_cons]; exact ⟨(h.arc _ _ edge).1,v⟩
    · rw [links,forall_mem_insert]; exact ⟨edge,q⟩
    rintro rfl
    exact .inr (orig e)
end Directed.Routes
