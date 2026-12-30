import Position58
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)


variable {E : V → V → Prop} {x y u v : V} {m n j : ℕ}
theorem divideTrace (p : Walk E x y d) (l : j≤d) : ∃ u, Trace E x y d j u := by
  induction p generalizing j with
  | nil x => rw [show j=0 by omega];exact ⟨x,traceOf (.nil _) (.nil _) rfl⟩
  | step e =>
    by_cases a : j=0
    · subst j;exact ⟨_,traceOf (.nil _) (.step e) rfl⟩
    rw [show j=1 by omega]
    exact ⟨_,traceOf (.step e) (.nil _) rfl⟩
  | @join a b c m n e f i k =>
    by_cases g : j≤m
    · obtain ⟨u,_,s,r⟩ := i g
      exact ⟨_,traceOf s (r.join f) (by omega)⟩
    obtain ⟨u,_,s,r⟩ := k (show j-m≤n by omega)
    have h := e.join s
    rw [show m+(j-m)=j by omega] at h
    exact ⟨_,traceOf h r (by omega)⟩

def Follows (E : V → V → Prop) (x y : V) (d : ℕ) (u v : V) : Prop :=
  ∃ i, Trace E x y d i u ∧ Trace E x y d (i+1) v

def Uses (E : V → V → Prop) (x y : V) (d : ℕ) (u v : V) : Prop :=
  Follows E x y d u v ∨ Follows E x y d v u

theorem following (p : Walk E x u n) (e : E u v) (s : Walk E v y m)
    (h : n+1+m=d) : Follows E x y d u v :=
  ⟨n,traceOf p ((Walk.step e).join s) (by omega),traceOf (p.join (.step e)) s h⟩

theorem uniqueBase {G : Graph V} (g : Tall G γ) (p : Walk G.adj x y γ)
    (h : ∀ n, Walk G.adj x y n → γ≤n) : Rigid G.adj x y γ := by
  have sh {w : G.simple.Walk x y} (e : w.length=γ) : w.IsPath := by
    rw [← SimpleGraph.Walk.bypass_eq_self_iff_isPath,← SimpleGraph.Walk.length_le_bypass_length_iff,e]
    exact h _ (carry w.bypass fun _ _ m => w.bypass.edges_subset_edgeSet m)
  obtain ⟨w,r,_⟩ := useEdges (G:=G) (fun _ _ e => G.symm e) (fun _ _ e => e) p
  have pin {v} {j : ℕ} (t : Trace G.adj x y γ j v) : w.getVert j=v := by
    obtain ⟨l,a,b⟩ := t
    obtain ⟨c,i,_⟩ := useEdges (G:=G) (fun _ _ e => G.symm e) (fun _ _ e => e) a
    obtain ⟨s,q,_⟩ := useEdges (G:=G) (fun _ _ e => G.symm e) (fun _ _ e => e) b
    have k : (c.append s).length=γ := by rw [SimpleGraph.Walk.length_append,i,q];omega
    have z : w=c.append s := by
      by_contra bad
      obtain ⟨_,_,_,o,t,u⟩ := (sh r).exists_isCycle_length_le_add_of_ne (sh k) bad
      have g1 : 2*γ+2 ≤ o.length := by exact_mod_cast le_trans g t.egirth_le_length
      omega
    rw [z,SimpleGraph.Walk.getVert_append,i]
    simp
  intro i a b c e
  exact (pin c).symm.trans (pin e)

theorem segment {I : SimpleGraph V} (p : I.Walk x y)
    (m : s(u,v) ∈ p.edges) :
    ∃ a b, s(u,v)=s(a,b) ∧ ∃ l : I.Walk x a, ∃ r : I.Walk b y,
      I.Adj a b ∧ l.length+1+r.length=p.length := by
  induction p with
  | nil => simp at m
  | @cons x y z h p ih =>
    rw [SimpleGraph.Walk.edges_cons,List.mem_cons] at m
    rcases m with e|w
    · exact ⟨_,_,e,.nil,p,h,by simp [Nat.add_comm]⟩
    obtain ⟨a,b,e,l,r,d,t⟩ := ih w
    exact ⟨a,b,e,.cons h l,r,d,by simp only [SimpleGraph.Walk.length_cons];omega⟩

theorem usedEdge {G : Graph V} (p : G.simple.Walk x y) (h : s(u,v) ∈ p.edges) :
    Uses G.adj x y p.length u v := by
  obtain ⟨a,b,e,l,r,d,t⟩ := segment p h
  have f := following (E:=G.adj) (carry l fun _ _ m => l.edges_subset_edgeSet m) d
    (carry r fun _ _ m => r.edges_subset_edgeSet m) t
  rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl f
  exact Or.inr f

end Tower
end
