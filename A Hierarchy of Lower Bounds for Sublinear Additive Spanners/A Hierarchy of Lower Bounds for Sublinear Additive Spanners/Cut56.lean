import Hierarchy.Core
import Private57
set_option autoImplicit false
open Hierarchy Hierarchy.Upper Hierarchy.High Finset
open scoped Classical
noncomputable section
namespace Terminal
variable {V : Type} {G H : Graph V} {x y u v : V} {γ a b t : ℕ}
def Tall (G : Graph V) (γ : ℕ) := ((2*γ+2:ℕ):ℕ∞) ≤ G.simple.egirth

theorem Tall.weak (g : Tall G γ) : Girth G γ := le_trans (by exact_mod_cast
  (show 2*γ+1 ≤ 2*γ+2 by omega)) g

theorem Tall.required (g : Tall G γ) {p : G.simple.Walk x y} (c : p.IsPath) (len : p.length=γ)
    (r : G.simple.Walk x y) (short : r.length ≤ γ+1) :
    γ ≤ r.length ∧ p.edges ⊆ r.edges := by
  have e : p=r.toPath.val := by
    by_contra z
    obtain ⟨_,_,_,s,w,h⟩ := c.exists_isCycle_length_le_add_of_ne r.toPath.property z
    have g1 : 2*γ+2 ≤ s.length := by exact_mod_cast le_trans g w.egirth_le_length
    have g2 : r.toPath.val.length ≤ r.length := r.length_bypass_le_length
    omega
  have h : r.toPath.val.length ≤ r.length := r.length_bypass_le_length
  rw [← e,len] at h
  exact ⟨h,by rw [e];exact r.edges_toPath_subset_edges⟩

abbrev cut (G : Graph V) (u v : V) := remove G {(u,v)}

theorem mono : (cut G u v).simple ≤ G.simple := fun _ _ e => e.1

theorem support {I J : SimpleGraph V} (s : I ≤ J) (p : I.Walk x y) :
    (p.mapLe s).support=p.support := by
  induction p with
  | nil => rfl
  | @cons a _ _ _ _ ih => exact congrArg (List.cons a) ih

theorem edges {I J : SimpleGraph V} (s : I ≤ J) (p : I.Walk x y) :
    (p.mapLe s).edges=p.edges := by
  induction p with
  | nil => rfl
  | @cons a b c e p ih => exact congrArg (List.cons s(a,b)) ih

theorem avoid (g : Tall G γ) (e : G.adj u v)
    (p : (cut G u v).simple.Walk u v) : 2*γ+1 ≤ p.length := by
  let f : G.simple.Adj u v := e
  let w := p.toPath.val
  let j := mono (G:=G) (u:=u) (v:=v)
  have h : (w.mapLe j).IsPath := by
    rw [SimpleGraph.Walk.isPath_def,support]
    exact (SimpleGraph.Walk.isPath_def _).mp p.toPath.property
  have n : f.toWalk ≠ w.mapLe j := by
    intro r
    have c : s(u,v) ∈ (w.mapLe j).edges := by rw [← r];simp
    rw [edges] at c
    exact (w.adj_of_mem_edges c).2 (.inl (mem_singleton_self _))
  have h1 : f.toWalk.IsPath := by simp [f.ne]
  obtain ⟨_,_,_,s,c,b⟩ := h1.exists_isCycle_length_le_add_of_ne h n
  have h2 : 2*γ+2 ≤ s.length := by exact_mod_cast le_trans g c.egirth_le_length
  have h3 : w.length ≤ p.length := p.length_bypass_le_length
  rw [SimpleGraph.Walk.length_mapLe,show f.toWalk.length=1 by rfl] at b
  omega
end Terminal
end
