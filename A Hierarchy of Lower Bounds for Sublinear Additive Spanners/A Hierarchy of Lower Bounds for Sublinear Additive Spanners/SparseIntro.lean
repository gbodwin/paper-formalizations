import Prescribed
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)


open Upper Fintype Finset
variable {left : X → V} {right : Y → V} {A : Finset (X × Y)} (B : Basis V left right A d r)
  {n q : ℕ}

def Witness (n d q : ℕ) (cut : ℝ) :=
  ∃ G : Graph (Fin n), G.simple.edgeFinset.card≤q*d ∧
    ∀ E : Edges (Fin n), (∀ x y, arc E x y → G.adj x y) → E.card<q →
      ∃ x y, Shortest G x y d ∧ ∀ m, Walk (arc E) x y m → cut≤m

theorem sparseIntro [Fintype V] [Nonempty V] {cut : ℝ} (split : splitMask B)
    (hv : Fintype.card V≤n) (hq : q≤A.card) (g : cut ≤ ((d+2*r:ℕ):ℝ)) :
    Witness n d q cut := by
  obtain ⟨ι⟩ : Nonempty (V ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact hv)
  obtain ⟨U,b,c⟩ := Finset.exists_subset_card_eq hq
  let G := Pad.graph ι (masked B (fun _ => True))
  let x (z : ↥U) := ι (left z.val.1)
  let y (z : ↥U) := ι (right z.val.2)
  have sh (z : ↥U) : Shortest G (x z) (y z) d :=
    Pad.shortest ι (Tower.shortest B ⟨_,b z.property⟩ trivial)
  choose path cost good using fun z => path_set (sh z).1
  let D := univ.biUnion path
  let S := subgraph G D
  have size : D.card≤q*d := by
    have a : (univ : Finset ↥U).card=q := by simp [c]
    rw [← a]
    apply card_biUnion_le_card_mul;exact fun z _ => cost z
  have keep (z : ↥U) : Shortest S (x z) (y z) d := by
    obtain ⟨m,w,k⟩ := (good z).lift (Upper.mono (subset_biUnion_of_mem path (mem_univ z)))
    have j := (sh z).2 _ (w.mono (fun _ _ e => e.1))
    exact ⟨le_antisymm k j ▸ w,fun _ l => (sh z).2 _ (l.mono (fun _ _ e => e.1))⟩
  refine ⟨S,(Upper.edges _ _).trans size,?_⟩
  intro E sub h
  by_contra! bad
  have force (z : ↥U) : ∃ e ∈ E,
      ¬ B.mask (·≠z.val) (Pad.back ι e.1) (Pad.back ι e.2) := by
    by_contra! ok
    obtain ⟨m,w,t⟩ := bad _ _ (keep z)
    have p : Walk (B.mask (·≠z.val)) (left z.val.1) (right z.val.2) m := by
      have lift (i j) (e : arc E i j) : B.mask (·≠z.val) (Pad.back ι i) (Pad.back ι j) :=
        e.elim (fun u => ok _ u) (fun u => B.sym _ _ _ (ok _ u))
      simpa only [x,y,Pad.cancel] using w.map (Pad.back ι) lift
    have v := B.gap _ _ (b z.property) m p
    simp only [ne_eq,not_true_eq_false,ite_false] at v
    exact t.not_ge (g.trans (by exact_mod_cast v))
  choose e mem cut using force
  let f : ↥U → ↥E := fun z => ⟨e z,mem z⟩
  have inj : Function.Injective f := by
    intro z v eq
    have j : e z=e v := congrArg Subtype.val eq
    by_contra ne
    have h := (sub (e z).1 (e z).2 (Or.inl (by simpa using mem z))).1.2.2.1
    have k (a : X × Y) : a≠z.val ∨ a≠v.val := by
      by_cases s : a=z.val
      · exact Or.inr fun w => ne (Subtype.ext (s.symm.trans w))
      exact Or.inl s
    have s := (split _ _ k _ _ h).resolve_left (cut z)
    rw [j] at s;exact cut v s
  exact h.not_ge (by simpa [c] using card_le_of_injective _ inj)

end Tower
end
