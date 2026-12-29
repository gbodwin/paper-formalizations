import SubsetFT.CutGroups
namespace SubsetFT.Costs
open Directed Sharp Rect Scale Std Path Path.Plan
variable {n L K k q N : Nat}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A]
variable {F : Plan n A} {W X S : Hit.V n} {P : Fin n → Fin n → Prop}

def Chain (F : Plan n A) (X : Hit.V n) :=
  ∀ x, x ∈ X → ∀ y, y ∈ X → F.anc x y ∨ F.anc y x

theorem nested (nd : S.Nodup) {x y : Fin n} (h : F.anc x y ∨ F.anc y x)
    (le : (targets F.anc S x).length ≤ (targets F.anc S y).length) :
    targets F.anc S x ⊆ targets F.anc S y := by
  intro t ht
  obtain ⟨hs,xt⟩ := targetMem.mp ht
  rcases h with xy|yx
  · apply Classical.byContradiction
    intro bad
    have ndy : (targets F.anc S y).Nodup := nd.sublist List.filter_sublist
    have h := (List.nodup_cons.mpr ⟨bad,ndy⟩).length_le_of_subset
      (l₂ := targets F.anc S x) (by
        intro u hu
        rcases List.mem_cons.mp hu with rfl|m
        · exact ht
        obtain ⟨r,k⟩ := targetMem.mp m
        exact targetMem.mpr ⟨r,xy.trans k⟩)
    rw [List.length_cons] at h
    omega
  exact targetMem.mpr ⟨hs,yx.trans xt⟩

/-- Faults with the same quotient of the surviving target count are a single
interval of a chain. This also handles arbitrarily many targets tied at an LCA. -/
theorem convexBand {x y z : Fin n} (nd : S.Nodup)
    (xy : F.anc x y) (yz : F.anc y z) (eq : band F.anc S K x = band F.anc S K z) :
    band F.anc S K y = band F.anc S K z := by
  have dec : ∀ {u v}, F.anc u v → band F.anc S K v ≤ band F.anc S K u := by
    intro u v uv
    have nv : (targets F.anc S v).Nodup := nd.sublist List.filter_sublist
    apply Nat.div_le_div_right
    apply nv.length_le_of_subset
    intro t ht
    obtain ⟨r,h⟩ := targetMem.mp ht
    exact targetMem.mpr ⟨r,uv.trans h⟩
  exact Nat.le_antisymm (Nat.le_trans (dec xy) (Nat.le_of_eq eq)) (dec yz)

theorem bandCase (chain : Chain F X) (nd : S.Nodup) (pk : 0 < K)
    (same : ∀ x, x ∈ X → band F.anc S K x = q)
    (scope : Scope F W X S P) (fit : X.length ≤ W.length) :
    ∃ U V, SplitCost F W X S P K U V := by
  by_cases empty : X = []
  · subst X;exact ⟨[],[],Nat.zero_le _,Nat.zero_le _,by simp [Handles]⟩
  let T := targets F.anc S
  have get : ∀ f : Fin n → Nat, ∃ x, x ∈ X ∧ ∀ y, y ∈ X → f x ≤ f y := by
    intro f
    obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil X empty
    obtain ⟨x,hx,_,rfl,l⟩ := minimum (A := Nat) X (fun x d => d = f x)
      (fun _ _ d h => ⟨d,h,fun _ g => Nat.le_of_eq (h.trans g.symm)⟩) ⟨z,hz,_,rfl⟩
    exact ⟨x,hx,fun y hy => l y hy _ rfl⟩
  obtain ⟨a,ha,lo⟩ := get fun x => (T x).length
  obtain ⟨b,hb,hi⟩ := get fun x => S.length - (T x).length
  have sub : ∀ v, T v ⊆ S := fun _ _ h => (targetMem.mp h).1
  have nt : ∀ v, (T v).Nodup := fun _ => nd.sublist List.filter_sublist
  have mx : ∀ x, x ∈ X → T x ⊆ T b := by
    intro x hx
    apply nested nd (chain x hx b hb)
    have := hi x hx
    have := (nt x).length_le_of_subset (sub x)
    change (T x).length ≤ (T b).length
    omega
  have mn : ∀ x, x ∈ X → T a ⊆ T x := fun x hx => nested nd (chain a ha x hx) (lo x hx)
  let E := (T b).filter fun t => !(T a).contains t
  have es : E ⊆ T b := fun _ h => (List.mem_filter.mp h).1
  have bound : E.length ≤ K := by
    have joint : (E ++ T a).Nodup := List.pairwise_append.mpr
      ⟨(nt b).sublist List.filter_sublist,nt a,by
        intro u hu v hv e
        have hu' : u ∉ T a := by simpa using (List.mem_filter.mp hu).2
        exact hu' (e.symm ▸ hv)⟩
    have h := joint.length_le_of_subset (l₂ := T b) (fun _ h =>
      (List.mem_append.mp h).elim (fun a => es a) (fun a => mn b hb a))
    rw [List.length_append] at h
    have eq : (T a).length/K = (T b).length/K := (same a ha).trans (same b hb).symm
    have l := Nat.mul_div_le (T a).length K
    rw [eq] at l
    have := Nat.div_add_mod (T b).length K
    have := Nat.mod_lt (T b).length pk
    omega
  refine twoCases scope fit E (T a) (fun _ h => sub b (es h)) bound (sub a)
    ((nt a).length_le_of_subset (sub a)) (fun x hx _ h => (targetMem.mp (mn x hx h)).2) ?_
  intro x hx t ht xt
  by_cases h : t ∈ T a
  · exact .inr h
  exact .inl (List.mem_filter.mpr ⟨mx x hx (targetMem.mpr ⟨ht,xt⟩),by simp [h]⟩)
end SubsetFT.Costs
