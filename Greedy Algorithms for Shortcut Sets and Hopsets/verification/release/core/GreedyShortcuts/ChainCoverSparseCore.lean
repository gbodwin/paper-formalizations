import GreedyShortcuts.ChainCoverFlowReduction

/-! Sparse cores for the edge-list bound of Lemma 5.6. The input vertex
count includes isolates, while the flow instance uses only vertices
listed as edge endpoints. -/
namespace GreedyShortcuts.ChainCoverFlow

open DirectedPaths CanonicalSegments ChainUnion ChainCover SimpleGraph Finset
open LinearDistancePreservers.ConsistentTiebreaking

variable {V : Type*} [Fintype V] [DecidableEq V]

def edgeVertices (edges : Finset (V × V)) : Finset V :=
  edges.image Prod.fst ∪ edges.image Prod.snd

omit [Fintype V] in
theorem edgeVertices_card (edges : Finset (V × V)) : (edgeVertices edges).card ≤ 2*edges.card := by
  unfold edgeVertices
  exact (Finset.card_union_le _ _).trans (by
    rw [two_mul]
    exact Nat.add_le_add Finset.card_image_le Finset.card_image_le)

def edgeGraph (edges : Finset (V × V)) (u v : V) : Prop := (u,v) ∈ edges

def coreGraph (edges : Finset (V × V)) (u v : edgeVertices edges) : Prop :=
  edgeGraph edges u v

private def coreEmbed (E : Finset (V × V)) : edgeVertices E ↪ V :=
  ⟨Subtype.val,Subtype.val_injective⟩

theorem core_acyclic (E : Finset (V × V)) (h : Acyclic (edgeGraph E)) :
    Acyclic (coreGraph E) := by
  intro x p hp
  let m := DirectedMap.hom (coreEmbed E) (coreEmbed E).injective
  have hm := DirectedMap.allowed_map (coreEmbed E) (coreEmbed E).injective
    (fun _ _ ha => ha) p hp
  exact (Walk.length_map m p).symm.trans (h (coreEmbed E x) (p.map m) hm)

private theorem walk_vertices_in_core (E : Finset (V × V)) {s t : V} (p : DWalk s t)
    (hp : Allowed (edgeGraph E) p) (hlen : 0<p.length) : ∀ x ∈ p.support,x ∈ edgeVertices E := by
  induction p with
  | nil => simp at hlen
  | @cons s u t he q ih =>
    obtain ⟨he',hq⟩ := (allowed_cons _ he q).mp hp
    have hs : s ∈ edgeVertices E :=
      mem_union_left _ (mem_image.mpr ⟨(s,u),he',rfl⟩)
    have hu : u ∈ edgeVertices E :=
      mem_union_right _ (mem_image.mpr ⟨(s,u),he',rfl⟩)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hs
    · cases q with
      | nil => simpa only [Walk.support_nil,List.mem_singleton.mp hx] using hu
      | cons h q => exact ih hq (by simp) x hx

private theorem exists_coreWalk (E : Finset (V × V)) {s t : V} (p : DWalk s t)
    (h : ∀ x ∈ p.support,x ∈ edgeVertices E) (hp : Allowed (edgeGraph E) p) :
    ∃ q : DWalk (⟨s,h s p.start_mem_support⟩ : edgeVertices E) ⟨t,h t p.end_mem_support⟩,
      Allowed (coreGraph E) q ∧ q.support.toFinset.map (coreEmbed E) = p.support.toFinset := by
  induction p with
  | nil => exact ⟨.nil,allowed_nil _ _,by simp [coreEmbed]⟩
  | @cons s u t he q ih =>
    have ha := (allowed_cons _ he q).mp hp
    let hq := fun z hz => h z (List.mem_cons_of_mem _ hz)
    obtain ⟨r,hr,hmap⟩ := ih hq ha.2
    let s' : edgeVertices E := ⟨s,h s (Walk.start_mem_support (.cons he q))⟩
    let u' : edgeVertices E := ⟨u,hq u q.start_mem_support⟩
    have hne : (⊤ : SimpleGraph (edgeVertices E)).Adj s' u' := by
      simpa using (show s' ≠ u' from fun heq => he.ne (Subtype.ext_iff.mp heq))
    refine ⟨.cons hne r,(allowed_cons (coreGraph E) hne r).mpr ⟨ha.1,hr⟩,?_⟩
    rw [Walk.support_cons,Walk.support_cons,List.toFinset_cons,List.toFinset_cons,
      Finset.map_insert,hmap]
    rfl

def liftChain (E : Finset (V × V)) (C : Chain (coreGraph E)) : Chain (edgeGraph E) where
  length := C.length
  node := fun i => C.node i
  injective := fun _ _ h => C.injective (Subtype.val_injective h)
  forward := by
    intro i j hij
    obtain ⟨p,hp⟩ := C.forward i j hij
    exact ⟨p.map (DirectedMap.hom (coreEmbed E) (coreEmbed E).injective),
      DirectedMap.allowed_map (coreEmbed E) (coreEmbed E).injective (fun _ _ ha => ha) p hp⟩

theorem liftChain_support (E : Finset (V × V)) (C : Chain (coreGraph E)) :
    (liftChain E C).support = C.support.map (coreEmbed E) := by
  ext v
  constructor
  · intro hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact mem_map.mpr ⟨C.node i,mem_image.mpr ⟨i,mem_univ _,rfl⟩,rfl⟩
  · intro hv
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨i,mem_univ _,rfl⟩

private theorem lift_covered (E : Finset (V × V)) {k : ℕ} (C : Fin k → Chain (coreGraph E)) :
    coveredVertices (fun i => liftChain E (C i)) = (coveredVertices C).map (coreEmbed E) := by
  ext v
  simp only [coveredVertices,mem_biUnion,mem_univ,true_and,liftChain_support,mem_map]
  constructor
  · rintro ⟨i,x,hx,rfl⟩
    exact ⟨x,⟨i,hx⟩,rfl⟩
  · rintro ⟨x,⟨i,hx⟩,rfl⟩
    exact ⟨i,x,hx,rfl⟩

/-- Lift a specified family of core chains. The singleton bound accounts
for paths at an isolated vertex. -/
theorem lift_core_family (E : Finset (V × V)) {k B : ℕ}
    (C : Fin k → Chain (coreGraph E))
    (hdis : Pairwise (fun i j => Disjoint (C i).support (C j).support))
    (hB : 1 ≤ B)
    (hcover : ∀ s t (p : DWalk s t), Allowed (coreGraph E) p →
      (p.support.toFinset \ coveredVertices C).card ≤ B) :
    Pairwise (fun i j => Disjoint (liftChain E (C i)).support (liftChain E (C j)).support) ∧
      ∀ s t (p : DWalk s t), Allowed (edgeGraph E) p →
        (p.support.toFinset \ coveredVertices (fun i => liftChain E (C i))).card ≤ B := by
  constructor
  · intro i j hij
    simpa only [liftChain_support,Finset.disjoint_map] using hdis hij
  · intro s t p hp
    by_cases hlen : 0 < p.length
    · let ha := walk_vertices_in_core E p hp hlen
      obtain ⟨q,hcore,hm⟩ := exists_coreWalk E p ha hp
      rw [← hm,lift_covered,← Finset.map_sdiff,Finset.card_map]
      exact hcover _ _ q hcore
    · cases p with
      | nil => exact (Finset.card_le_card Finset.sdiff_subset).trans (by simpa using hB)
      | cons h p => simp at hlen

/-- A cover of the nonisolated core with `min ℓ N` slots lifts to the
full graph, whose other walks can only be singleton walks. The bound
`n/ℓ` is stronger than Definition 5.5's bound `2n/ℓ`. -/
theorem sparse_cover_lift (E : Finset (V × V)) (ell : ℕ) (he : 0<ell)
    (hn : ell ≤ Fintype.card V)
    (getCore : 0 < (edgeVertices E).card →
      ∃ C : Fin (min ell (edgeVertices E).card) → Chain (coreGraph E),
        Pairwise (fun i j => Disjoint (C i).support (C j).support) ∧
        ∀ s t (p : DWalk s t), Allowed (coreGraph E) p →
          (p.support.toFinset \ coveredVertices C).card ≤
            (edgeVertices E).card / min ell (edgeVertices E).card) :
    ∃ k ≤ ell, ∃ C : Fin k → Chain (edgeGraph E),
      Pairwise (fun i j => Disjoint (C i).support (C j).support) ∧
      ∀ s t (p : DWalk s t), Allowed (edgeGraph E) p →
        (p.support.toFinset \ coveredVertices C).card ≤ Fintype.card V / ell := by
  have hone : 1 ≤ Fintype.card V / ell :=
    (Nat.le_div_iff_mul_le he).mpr (by simpa only [Nat.one_mul] using hn)
  by_cases hpos : 0 < (edgeVertices E).card
  · obtain ⟨C,hdis,hC⟩ := getCore hpos
    have hratio : (edgeVertices E).card / min ell (edgeVertices E).card ≤ Fintype.card V / ell := by
      by_cases hh : ell ≤ (edgeVertices E).card
      · rw [min_eq_left hh]
        exact Nat.div_le_div_right (Finset.card_le_univ _)
      · rw [min_eq_right (by omega),Nat.div_self hpos]
        exact hone
    obtain ⟨hd,hc⟩ := lift_core_family E C hdis hone
      (fun s t p hp => (hC s t p hp).trans hratio)
    exact ⟨_,min_le_left _ _,fun i => liftChain E (C i),hd,hc⟩
  · refine ⟨0,Nat.zero_le _,Fin.elim0,?_,?_⟩
    · intro i
      exact i.elim0
    · intro s t p hp
      by_cases hlen : 0<p.length
      · have hv := walk_vertices_in_core E p hp hlen s p.start_mem_support
        exact False.elim (hpos (Finset.card_pos.mpr ⟨s,hv⟩))
      · cases p with
        | nil => exact (Finset.card_le_card Finset.sdiff_subset).trans (by simpa using hone)
        | cons h p => simp at hlen

/-- Lemma 5.6's cover guarantee via the split network on the edge-list
core, with the two external routines supplied by their contracts. -/
theorem paper_cover_from_subroutines (E : Finset (V × V)) (hG : Acyclic (edgeGraph E))
    (ell : ℕ) (he : 0 < ell) (hn : ell ≤ Fintype.card V)
    (solve : let k := min ell (edgeVertices E).card
      0 < (edgeVertices E).card → ∃ f : Flow (coreGraph E) k k,f.IsMinCost)
    (extract : let k := min ell (edgeVertices E).card
      ∀ f : Flow (coreGraph E) k k,Acyclic f.supportEdge → f.EncodesUnitPaths → Nonempty (Extraction f)) :
    ∃ k ≤ ell, ∃ C : Fin k → Chain (edgeGraph E),
      Pairwise (fun i j => Disjoint (C i).support (C j).support) ∧
      ∀ s t (p : DWalk s t), Allowed (edgeGraph E) p →
        (p.support.toFinset \ coveredVertices C).card ≤ Fintype.card V / ell := by
  apply sparse_cover_lift E ell he hn
  intro hpos
  have hk : 0 < min ell (edgeVertices E).card := by omega
  simpa only [Fintype.card_coe] using cover_from_subroutines (coreGraph E) (core_acyclic E hG)
    _ hk (solve hpos) extract

end GreedyShortcuts.ChainCoverFlow
