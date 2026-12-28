import RestorableShortestPaths.LowerForcing
import RestorableShortestPaths.CoreApplications

namespace RestorableShortestPaths.AppendixTree.Lower
open Comb
variable {ds : List ℕ} {σ χ : ℕ}

def sources (σ χ : ℕ) (p : Leaf ds) : Finset (Point ds σ χ) :=
  Finset.univ.image fun i => inside i (root p)

theorem sources_card (p : Leaf ds) : (sources σ χ p).card=σ := by
  have hinj : Function.Injective (fun i : Fin σ => inside (χ := χ) i (root p)) := by
    intro i j h
    exact congrArg Prod.fst (Sum.inl.inj h)
  simp [sources,Finset.card_image_of_injective _ hinj]

noncomputable def leafOf (w : {w // w ∈ terminals ds}) : Leaf ds := (terminal_iff.mp w.2).choose

theorem leafOf_word (w : {w // w ∈ terminals ds}) : (leafOf w).word=w.val :=
  (terminal_iff.mp w.2).choose_spec

abbrev Pairs (ds : List ℕ) (σ χ : ℕ) := Fin σ × {w // w ∈ terminals ds} × Fin χ

noncomputable def bridge (z : Pairs ds σ χ) : Sym2 (Point ds σ χ) :=
  s(inside z.1 (tip (leafOf z.2.1)),outside z.2.2)

theorem bridge_injective : Function.Injective (@bridge ds σ χ) := by
  rintro ⟨i,w,x⟩ ⟨j,v,y⟩ h
  rcases Sym2.eq_iff.mp h with h|h
  · have hi := Sum.inl.inj h.1
    have hxy := Sum.inr.inj h.2
    obtain ⟨rfl,hv⟩ := Prod.mk.inj hi
    have hv' := congrArg (fun z : Vertex ds => z.val.reverse) hv
    simp only [tip_val,List.reverse_reverse,leafOf_word] at hv'
    obtain rfl := Subtype.ext hv'
    obtain rfl := hxy
    rfl
  · cases h.1

theorem pen_cost_bound (p : Route (Point ds σ χ)) : cost penalty p ≤ (p.length:ℤ)*ds.prod := by
  induction p with
  | nil => simp
  | cons a p ih =>
    rw [cost_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    linarith [(pen_bounds a).2]

theorem vertices_count : Fintype.card (Point ds σ χ)=σ*(nodes ds).card+χ := by
  simp [Point,Vertex,Comb.count]

/-- One global family, before the choice of any failed edges. -/
theorem generator (ds : List ℕ) (σ χ f : ℕ) :
    let G := graph ds σ χ
    ∃ E M ρ, Generates G f (SymmetricWeights.weights M penalty E) ρ ∧
      RPTS G f ρ ∧ Stable G f ρ ∧ FamilyConsistent G f ρ ∧
      ∀ F, Valid G F → F.length ≤ f → Symmetric (G.without F) (ρ F) := by
  classical
  intro G
  obtain ⟨E,hE⟩ := finiteVertices.edges G
  let M : ℤ := (Fintype.card (Point ds σ χ):ℤ)*ds.prod
  have hM : 0 ≤ M := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hcap {s t : Point ds σ χ} {p : Route (Point ds σ χ)} (_ : Walk G s t p) (hp : Simple t p) :
      cost penalty p ≤ M := by
    have hh := List.Nodup.length_le_card hp
    simp only [vertices,List.length_append,List.length_map,List.length_singleton] at hh
    exact (pen_cost_bound _).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show p.length ≤ Fintype.card (Point ds σ χ) by omega)) (Int.natCast_nonneg _))
  obtain ⟨ρ,hg,hr,hs,hc,hy⟩ := SymmetricWeights.family G E hE M hM penalty
    (fun a => (pen_bounds a).1) pen_sym (fun _ hw => hcap (by assumption) hw) f
  exact ⟨E,M,ρ,hg,hr,hs,hc,hy⟩

/-- Exact lower bound on the actual *undirected* sourcewise overlay edge set.
The quantified scheme is stable, consistent, symmetric, and fault-set
indexed. The selected overlay is a fault-tolerant preserver for all targets. -/
theorem exact_overlay (σ χ : ℕ) (seed : Leaf ds) :
    let G := graph ds σ χ
    let S := sources σ χ seed
    let f := ds.length
    S.card=σ ∧ ∃ ρ, RPTS G f ρ ∧ Stable G f ρ ∧ FamilyConsistent G f ρ ∧
      SetIndexed G f ρ ∧ (∀ F, Valid G F → F.length ≤ f → Symmetric (G.without F) (ρ F)) ∧
      let H := graphOf (overlay G ρ f S)
      Preserver G H S Finset.univ f ∧ σ*ds.prod*χ ≤ (edges H).card := by
  classical
  intro G S f
  refine ⟨sources_card seed,?_⟩
  obtain ⟨E,M,ρ,hg,hr,hs,hc,hy⟩ := generator ds σ χ f
  refine ⟨ρ,hr,hs,hc,hg.setIndexed,hy,sourcewise hr hc S,?_⟩
  let H := graphOf (overlay G ρ f S)
  have included (a : Pairs ds σ χ) : bridge a ∈ edges H := by
    obtain ⟨i,w,x⟩ := a
    let p := leafOf w
    let F : Route (Point ds σ χ) := (failures p).map (arcIn i)
    have hv : Valid G F := lift_valid _ _ (failures_valid p)
    have budget : F.length ≤ f := by simpa [F,failures,f] using actual_fault_budget p
    have hj := (toTarget_walk i p x).reach
    have hsel := (hg F hv budget).hit hj
    have ending := forced i p x hsel
    apply mem_edges.mpr
    refine ⟨by simp [inside,outside],Or.inl (mem_overlay.mpr ⟨inside i (root p),?_,F,hv,budget,hj,ending⟩)⟩
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,congrArg (inside i) (root_eq seed p)⟩
  have hle := Finset.card_le_card (show Finset.univ.image (@bridge ds σ χ) ⊆ edges H by
    intro z hz
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hz
    exact included a)
  rw [Finset.card_image_of_injective _ bridge_injective] at hle
  simpa [Pairs,terminals_card,Nat.mul_assoc] using hle

end RestorableShortestPaths.AppendixTree.Lower
