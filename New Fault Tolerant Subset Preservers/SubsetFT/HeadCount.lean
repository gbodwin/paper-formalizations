import SubsetFT.ArcIdentity
namespace SubsetFT.Intersection
open Scale Review Select Std
variable {n : Nat} {r s x y z u v : Fin n} {G H : Rel n} {p q : Fin n → Fin n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w W : Cost n A}
variable {U O : Fin n → Prop}

/-- Vertices of the offshoot at x with successor y. -/
def side (B : Rel n) (x y v : Fin n) := B x v ∧ ¬B y v ∧ v ≠ x

/-- A tree edge occurrence keeps its failure index, even across intersections. -/
def occurrence (G : Rel n) (w : Cost n A) (s : Fin n) (p : Fin n → Fin n)
    (r z : Fin n) (a : Fin n → Fin n → Fin n → Fin n) (i : Fin n × Fin n × Fin n) :=
  let B := Below G w s p
  let x := i.1
  B r x ∧ ∃ y, Next B x y z ∧
    tree (Aux G w s (fun j => ¬B x j) (side B x y)) (a x z) i.2.1 i.2.2 ∧ G i.2.1 i.2.2

variable {a : Fin n → Fin n → Fin n → Fin n}

/-- Lines 515–520. Count the sum before taking the union. Even when
source entries survive, the head determines the failure and then the parent. -/
theorem sumBound (pos : Positive G w) (L : List (Fin n × Fin n × Fin n))
    (nd : L.Nodup) (valid : ∀ i ∈ L, occurrence G w s p r z a i) :
    (L.map (fun i => i.2.2)).Nodup ∧ L.length ≤ (branch G w s p r).length := by
  have facts : ∀ i ∈ L, Below G w s p r i.2.2 ∧
      LCA (Below G w s p) i.1 i.2.2 z ∧ a i.1 z i.2.2 = i.2.1 := by
    intro i hi
    obtain ⟨rx,y,nx,h,_⟩ := valid i hi
    obtain ⟨xv,no,_⟩ := h.1.1
    exact ⟨rx.trans xv,offLCA nx xv no,h.2⟩
  have inj : (L.map (fun i => i.2.2)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nd
    rintro ⟨x,u,v⟩ ⟨x',u',v'⟩ hi hj ne eq
    change v = v' at eq
    subst v'
    obtain ⟨_,f,h⟩ := facts _ hi
    obtain ⟨_,g,k⟩ := facts _ hj
    have same : x = x' := lca_unique pos f g
    subst x'
    have par : u = u' := h.symm.trans k
    exact ne (by rw [par])
  refine ⟨inj,?_⟩
  have sub : L.map (fun i => i.2.2) ⊆ branch G w s p r := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    exact member_branch.mpr (facts i hi).1
  simpa using inj.length_le_of_subset sub

/-- The very same arcs and both connector lists are covered by the
existing Haux bound, regardless of edge-tag or price filtering. -/
theorem faithful (pos : Positive G w) (C : List (Index n)) (e f : Index n → Fin n × Fin n)
    (keep : ∀ u v, H u v → (∃ x, occurrence G w s p r z a (x,u,v)) ∨
      ∃ i ∈ C, (u,v) = e i ∨ (u,v) = f i) :
    AtMost true H ((branch G w s p r).length + 2*C.length) := by
  obtain ⟨D,cover,len⟩ := count19 pos s p r z a C e f
  refine ⟨D,?_,len⟩
  intro u v h
  apply cover
  rcases keep u v h with ⟨x,rx,y,nx,t,g⟩|k
  · obtain ⟨xv,no,ne⟩ := t.1.1
    exact .inl ⟨x,y,z,⟨rx,rfl⟩,nx,xv,no,ne,t.2,g⟩
  exact .inr k

end SubsetFT.Intersection
