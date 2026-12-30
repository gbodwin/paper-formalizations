import Cut56
set_option autoImplicit false
open Hierarchy Hierarchy.Upper Hierarchy.High Finset
open scoped Classical
noncomputable section
namespace Terminal
variable {V : Type} {G H : Graph V} {x y u v : V} {γ a b t : ℕ}

variable (g : Tall G γ) (e : G.adj u v)
include g e in
theorem apart (p : (cut G u v).simple.Walk x u) (q : (cut G u v).simple.Walk y v)
    (s : p.length+q.length<γ) {z : V} (f : z ∈ p.support) (h : z ∈ q.support) :
    False := by
  have a := avoid g e ((p.dropUntil z f).reverse.append (q.dropUntil z h))
  rw [SimpleGraph.Walk.length_append,SimpleGraph.Walk.length_reverse] at a
  have := p.length_dropUntil_le_length f
  have := q.length_dropUntil_le_length h
  omega

def Via (G : Graph V) (x y : V) (γ : ℕ) (d : Sym2 V) :=
  ∃ p : G.simple.Walk x y, p.IsPath ∧ p.length=γ ∧ d ∈ p.edges

include g e in
theorem connect {p : (cut G u v).simple.Walk x u} {q : (cut G u v).simple.Walk y v}
    (s : p.length+q.length+1=γ) (f : p.IsPath) (h : q.IsPath) : Via G x y γ s(u,v) := by
  let j := mono (G:=G) (u:=u) (v:=v)
  let w := (p.mapLe j).append (.cons (show G.simple.Adj u v from e) (q.mapLe j).reverse)
  refine ⟨w,?_,?_,?_⟩
  · simp only [w,SimpleGraph.Walk.isPath_def,SimpleGraph.Walk.support_append,
      SimpleGraph.Walk.support_cons,List.tail_cons,SimpleGraph.Walk.support_reverse,support,
      List.nodup_append]
    refine ⟨(SimpleGraph.Walk.isPath_def _).mp f,List.nodup_reverse.mpr
      ((SimpleGraph.Walk.isPath_def _).mp h),?_⟩
    rintro a ha b hb rfl
    exact apart g e p q (by omega) ha (List.mem_reverse.mp hb)
  · simp only [w,SimpleGraph.Walk.length_append,SimpleGraph.Walk.length_cons,
      SimpleGraph.Walk.length_reverse,SimpleGraph.Walk.length_mapLe];omega
  simp [w]

variable [Fintype V]
include g in
theorem volume' (deg : ∀ z, t+γ+1 ≤ (nbr G univ z).card) (s : a<γ)
    (u v x : V) : t^a ≤ (front (cut G u v) univ x a).card := by
  have d (z : V) (_ : z ∈ (univ : Finset V)) :
      t+γ ≤ (nbr (cut G u v) univ z).card := by
    let y := if z=u then v else u
    have sub : nbr G univ z ⊆ insert y (nbr (cut G u v) univ z) := by
      intro w hw
      by_cases f : w=y
      · exact mem_insert.mpr (.inl f)
      obtain ⟨m,n⟩ := mem_filter.mp hw
      refine mem_insert.mpr (.inr (mem_filter.mpr ⟨m,n,?_⟩))
      simp only [arc,mem_singleton,Prod.mk.injEq]
      rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact f (by simp [y])
      exact f (by unfold y;split <;> simp_all)
    have := (card_le_card sub).trans (card_insert_le _ _)
    have := deg z
    omega
  cases a with
  | zero =>
    rw [pow_zero]
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,.nil,by simp,rfl⟩⟩
  | succ i =>
    rw [pow_succ']
    exact (Nat.mul_le_mul_right _ ((show t≤t+γ by omega).trans (d x (mem_univ _)))).trans
      (volume (subGirth (H:=cut G u v) g.weak (fun _ _ f => f.1)) d x (by omega))

include g e in
theorem separate (s : a+b+1=γ) :
    Disjoint (front (cut G u v) univ u a) (front (cut G u v) univ v b) := by
  apply disjoint_left.mpr
  intro z h k
  obtain ⟨p,_,f⟩ := (mem_filter.mp h).2
  obtain ⟨q,_,w⟩ := (mem_filter.mp k).2
  exact apart g e p q (by omega) p.start_mem_support q.start_mem_support
end Terminal
end
