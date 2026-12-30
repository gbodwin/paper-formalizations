import Child59
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)

open Hierarchy.High
variable [Fintype V] (G : Graph V) (S T : Finset V) (γ : ℕ)

theorem labelled (g : Tall G γ) (A : Finset (↥S × ↥T)) (sub : A ⊆ pairs G S T γ)
    (priv : ∀ z ∈ A, ∃ e ∈ route G S T γ z, ∀ w ∈ A, e ∈ route G S T γ w → w=z) :
    ∃ B : Basis V (fun x : ↥S => x.val) (fun y : ↥T => y.val) A γ 1,
      B.mask (fun _ => True) = (keep G S T γ).adj ∧
      ∃ key : ↥A → Sym2 V, (∀ z, key z ∈ route G S T γ z.val) ∧
      Matches B (fun z u v => ∃ w : ↥A, z=w.val ∧ s(u,v)=key w) := by
  have pick (z : ↥A) := priv z.val z.property
  choose key used owner using pick
  let E (f : (↥S × ↥T) → Prop) (x y : V) :=
    (keep G S T γ).adj x y ∧ ∀ z : ↥A, s(x,y) = key z → f z.val
  have sy (f) (x y) (h : E f x y) : E f y x :=
    ⟨(keep G S T γ).symm h.1,fun z e => h.2 z ((Sym2.eq_swap ..).trans e)⟩
  have eq : E (fun _ => True) = (keep G S T γ).adj := by
    funext x y
    exact propext ⟨fun h => h.1,fun h => ⟨h,fun _ _ => trivial⟩⟩
  refine ⟨⟨E,sy,fun f r h _ _ e => ⟨e.1,fun z w => h _ (e.2 z w)⟩,?_,?_⟩,eq,key,used,?_⟩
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

  have high : Tall (keep G S T γ) γ := le_trans g (SimpleGraph.egirth_anti (keep_le G S T γ))
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro z m
    change Rigid (E (fun _ => True)) _ _ _
    rw [eq]
    obtain ⟨p,l,r,_,f⟩ := along G S T γ z (sub m)
    apply uniqueBase high
    · have k := carry (E:=(keep G S T γ).adj) p (fun _ _ e => f _ e)
      rwa [r] at k
    intro n w
    obtain ⟨a,b,_⟩ := useEdges (G:=G) (fun _ _ e => (keep G S T γ).symm e)
      (fun _ _ e => keep_le G S T γ e) w
    by_cases u : γ≤n
    · exact u
    have := (g.required l r a (by omega)).1
    omega
  · rintro _ u v ⟨w,rfl,e⟩
    exact ⟨w,rfl,(Sym2.eq_swap ..).trans e⟩
  · rintro _ _ _ ⟨w,rfl,_⟩;exact w.property
  · rintro _ u v ⟨w,rfl,e⟩
    change Uses (E (fun _ => True)) _ _ _ _ _
    rw [eq]
    obtain ⟨p,_,r,m,f⟩ := along G S T γ w.val (sub w.property)
    have k : ∀ e ∈ p.edges, e ∈ (keep G S T γ).simple.edgeSet := by
      intro a b
      apply SimpleGraph.mem_edgeFinset.mp
      rw [kept_eq];exact f _ b
    have j := used w
    rw [m,List.mem_toFinset,← e] at j
    have a := usedEdge (G:=keep G S T γ) (u:=u) (v:=v) (p.transfer _ k)
      (by rw [p.edges_transfer];exact j)
    rwa [p.length_transfer,r] at a
  intro f u v
  change E f u v ↔ E (fun _ => True) u v ∧ _
  exact ⟨fun e => ⟨⟨e.1,fun _ _ => trivial⟩,by rintro _ ⟨k,rfl,w⟩;exact e.2 k w⟩,
    fun e => ⟨e.1.1,fun z h => e.2 _ ⟨z,rfl,h⟩⟩⟩

end Tower
end
