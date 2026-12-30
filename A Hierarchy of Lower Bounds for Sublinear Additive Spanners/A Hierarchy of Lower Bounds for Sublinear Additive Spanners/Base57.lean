import Cover56
import UnequalFit
set_option autoImplicit false
open Hierarchy Hierarchy.Upper Hierarchy.High Finset
open scoped Classical
noncomputable section
namespace Terminal
variable {V : Type} {G H : Graph V} {x y u v : V} {γ a b t : ℕ}


theorem carry {I : SimpleGraph V} (p : I.Walk x y) {E : V → V → Prop}
    (g : ∀ u v, s(u,v) ∈ p.edges → E u v) : Walk E x y p.length := by
  induction p with
  | nil => exact .nil _
  | cons e p ih =>
    rw [SimpleGraph.Walk.length_cons,Nat.add_comm]
    exact .join (.step (g _ _ (by simp))) (ih fun u v m => g u v (by simp [m]))

theorem useEdges {E : V → V → Prop} (sym : ∀ x y, E x y → E y x)
    (sub : ∀ x y, E x y → G.adj x y) (p : Walk E x y a) :
    ∃ w : G.simple.Walk x y, w.length=a ∧ ∀ i j, s(i,j) ∈ w.edges → E i j := by
  induction p with
  | nil => exact ⟨.nil,rfl,by simp⟩
  | @step i j e =>
    refine ⟨(show G.simple.Adj i j from sub _ _ e).toWalk,rfl,?_⟩
    intro u v z
    simp only [SimpleGraph.Adj.toWalk,SimpleGraph.Walk.edges_cons,
      SimpleGraph.Walk.edges_nil,List.mem_singleton,Sym2.eq_iff] at z
    rcases z with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact e
    exact sym _ _ e
  | join _ _ i j =>
    obtain ⟨p,rfl,f⟩ := i
    obtain ⟨q,rfl,g⟩ := j
    refine ⟨p.append q,SimpleGraph.Walk.length_append _ _,?_⟩
    intro u v z
    rw [SimpleGraph.Walk.edges_append,List.mem_append] at z
    exact z.elim (f _ _) (g _ _)

structure Basis {X Y : Type} (V : Type) (left : X → V) (right : Y → V)
    (A : Finset (X × Y)) (d r : ℕ) where
  mask : ((X × Y) → Prop) → V → V → Prop
  sym : ∀ f x y, mask f x y → mask f y x
  mono : ∀ f g, (∀ z, f z → g z) → ∀ x y, mask f x y → mask g x y
  safe : ∀ f z, z ∈ A → f z → Walk (mask f) (left z.1) (right z.2) d
  gap : ∀ f z, z ∈ A → ∀ n, Walk (mask f) (left z.1) (right z.2) n →
    d + (if f z then 0 else 2*r) ≤ n

variable [Fintype V] (G : Graph V) (S T : Finset V) (γ : ℕ)

theorem basis (g : Tall G γ) (A : Finset (↥S × ↥T)) (sub : A ⊆ pairs G S T γ)
    (priv : ∀ z ∈ A, ∃ e ∈ route G S T γ z, ∀ w ∈ A, e ∈ route G S T γ w → w=z) :
    ∃ B : Basis V (fun x : ↥S => x.val) (fun y : ↥T => y.val) A γ 1,
      B.mask (fun _ => True) = (keep G S T γ).adj := by
  have pick (z : ↥A) := priv z.val z.property
  choose key used owner using pick
  let E (f : (↥S × ↥T) → Prop) (x y : V) :=
    (keep G S T γ).adj x y ∧ ∀ z : ↥A, s(x,y) = key z → f z.val
  have sy (f) (x y) (h : E f x y) : E f y x :=
    ⟨(keep G S T γ).symm h.1,fun z e => h.2 z ((Sym2.eq_swap ..).trans e)⟩
  refine ⟨⟨E,sy,fun f r h _ _ e => ⟨e.1,fun z w => h _ (e.2 z w)⟩,?_,?_⟩,?_⟩
  · intro f z h a
    obtain ⟨p,_,r,gp,u⟩ := along G S T γ z (sub h)
    rw [← r]
    apply carry p
    intro i j w
    refine ⟨u _ w,fun k e => ?_⟩
    have m := owner k z h (by rw [gp,List.mem_toFinset,← e];exact w)
    rwa [← m]
  · intro f z h n t
    obtain ⟨p,m,r,gp,_⟩ := along G S T γ z (sub h)
    by_cases b : n ≤ γ+1
    · obtain ⟨w,q,e⟩ := useEdges (G:=G) (sy f) (fun _ _ v => keep_le G S T γ v.1) t
      obtain ⟨lo,inc⟩ := g.required m r w (by omega)
      let k : ↥A := ⟨z,h⟩
      have keymem : key k ∈ w.edges := inc (by
        have u : key k ∈ route G S T γ z := used k
        rwa [gp,List.mem_toFinset] at u)
      obtain ⟨i,j,x⟩ : ∃ i j, key k=s(i,j) :=
        Sym2.ind (f:=fun d => ∃ i j, d=s(i,j)) (fun _ _ => ⟨_,_,rfl⟩) _
      rw [x] at keymem
      have u : f z := (e i j keymem).2 k x.symm
      rw [ite_eq_left u];omega
    split <;> omega
  funext x y
  exact propext ⟨fun h => h.1,fun h => ⟨h,fun _ _ => trivial⟩⟩
end Terminal
end
