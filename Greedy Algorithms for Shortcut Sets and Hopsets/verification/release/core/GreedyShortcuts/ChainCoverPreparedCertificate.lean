import GreedyShortcuts.ChainCoverPrepareInput
import GreedyShortcuts.ChainCoverFlowExtract
import GreedyShortcuts.ChainCoverSparseCore

/-! Decode an accepted optimum certificate back to original numeric
labels. The statement includes all ambient vertices, even when their
labels never appeared in an edge record. -/
namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open DirectedPaths CanonicalSegments ChainUnion ChainCover Finset SimpleGraph
open LinearDistancePreservers.ConsistentTiebreaking

/-- The strict graph represented by the original records on the declared
ambient range. This is a specification, outside the executable pipeline. -/
def originalEdges (total : ℕ) (records : List (ℕ × ℕ)) : Finset (Fin total × Fin total) :=
  univ.filter (fun e => (e.1.val,e.2.val) ∈ records ∧ e.1 ≠ e.2)

theorem mem_originalEdges {total : ℕ} {records : List (ℕ × ℕ)} {a b : Fin total} :
    (a,b) ∈ originalEdges total records ↔ (a.val,b.val) ∈ records ∧ a ≠ b := by
  simp [originalEdges]

/-- Work with the original raw relation or its strict support. Native
directed walks have distinct endpoints on each dart. -/
theorem original_walk_iff {total : ℕ} (records : List (ℕ × ℕ)) {s t : Fin total} (q : DWalk s t) :
    Allowed (edgeGraph (originalEdges total records)) q ↔
      Allowed (fun u v => (u.val,v.val) ∈ records) q := by
  constructor
  · intro h d hd
    exact (mem_originalEdges.mp (h d hd)).1
  · intro h d hd
    exact mem_originalEdges.mpr ⟨h d hd,d.adj.ne⟩

private theorem endpoint_iff {total : ℕ} {records : List (ℕ × ℕ)}
    (bound : ∀ a b, (a,b) ∈ records → a < total ∧ b < total) (v : Fin total) :
    v ∈ edgeVertices (originalEdges total records) ↔
      ∃ e ∈ records, e.1 ≠ e.2 ∧ (v.val = e.1 ∨ v.val = e.2) := by
  simp only [edgeVertices,mem_union,mem_image]
  constructor
  · rintro (⟨⟨a,b⟩,he,rfl⟩ | ⟨⟨a,b⟩,he,rfl⟩)
    · obtain ⟨hr,hn⟩ := mem_originalEdges.mp he
      exact ⟨(a.val,b.val),hr,fun h => hn (Fin.ext h),Or.inl rfl⟩
    · obtain ⟨hr,hn⟩ := mem_originalEdges.mp he
      exact ⟨(a.val,b.val),hr,fun h => hn (Fin.ext h),Or.inr rfl⟩
  · rintro ⟨⟨a,b⟩,he,hn,hv⟩
    obtain ⟨ha,hb⟩ := bound a b he
    let x : Fin total := ⟨a,ha⟩
    let y : Fin total := ⟨b,hb⟩
    have hm : (x,y) ∈ originalEdges total records :=
      mem_originalEdges.mpr ⟨he,fun h => hn (congrArg Fin.val h)⟩
    exact hv.imp (fun h => ⟨(x,y),hm,Fin.ext h.symm⟩) (fun h => ⟨(x,y),hm,Fin.ext h.symm⟩)

private theorem label_lt {total : ℕ} {records : List (ℕ × ℕ)} {p : Prepared}
    (hp : p.Matches records) (bound : ∀ a b, (a,b) ∈ records → a < total ∧ b < total)
    (i : Fin p.labels.size) : p.label i < total := by
  obtain ⟨⟨a,b⟩,he,_,h⟩ := (hp.vertices _).mp ⟨i,rfl⟩
  rcases h with heq | heq
  · exact heq.symm ▸ (bound a b he).1
  · exact heq.symm ▸ (bound a b he).2

private def coreVertex {total : ℕ} {records : List (ℕ × ℕ)} {p : Prepared}
    (hp : p.Matches records) (bound : ∀ a b, (a,b) ∈ records → a < total ∧ b < total)
    (i : Fin p.labels.size) : edgeVertices (originalEdges total records) :=
  ⟨⟨p.label i,label_lt hp bound i⟩,(endpoint_iff bound _).mpr ((hp.vertices _).mp ⟨i,rfl⟩)⟩

private noncomputable def coreEquiv {total : ℕ} {records : List (ℕ × ℕ)} {p : Prepared}
    (hp : p.Matches records) (bound : ∀ a b, (a,b) ∈ records → a < total ∧ b < total) :
    Fin p.labels.size ≃ edgeVertices (originalEdges total records) :=
  Equiv.ofBijective (coreVertex hp bound) ⟨by
    intro i j h
    exact hp.injective (congrArg (fun z : edgeVertices (originalEdges total records) => z.val.val) h),
    by
      intro v
      obtain ⟨i,hi⟩ := (hp.vertices v.val.val).mpr ((endpoint_iff bound v.val).mp v.property)
      exact ⟨i,Subtype.ext (Fin.ext hi)⟩⟩

private theorem coreEquiv_edges {total : ℕ} {records : List (ℕ × ℕ)} {p : Prepared}
    (hp : p.Matches records) (bound : ∀ a b, (a,b) ∈ records → a < total ∧ b < total)
    (i j : Fin p.labels.size) :
    p.graph i j ↔ coreGraph (originalEdges total records) (coreEquiv hp bound i) (coreEquiv hp bound j) := by
  rw [hp.edges]
  change _ ↔ ( (coreVertex hp bound i).val,(coreVertex hp bound j).val ) ∈ originalEdges total records
  rw [mem_originalEdges]
  simp only [coreVertex]
  constructor
  · rintro ⟨he,hn⟩
    exact ⟨he,fun eq => hn (congrArg Fin.val eq)⟩
  · rintro ⟨he,hn⟩
    exact ⟨he,fun eq => hn (Fin.ext eq)⟩

private def relabelChain {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    {G : U → U → Prop} {H : V → V → Prop} (f : U ↪ V)
    (hf : ∀ a b,G a b → H (f a) (f b)) (C : Chain G) : Chain H where
  length := C.length
  node := fun i => f (C.node i)
  injective := fun _ _ h => C.injective (f.injective h)
  forward i j hij := by
    obtain ⟨q,hq⟩ := C.forward i j hij
    exact ⟨q.map (DirectedMap.hom f f.injective),DirectedMap.allowed_map f f.injective hf q hq⟩

private theorem relabelChain_support {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {G : U → U → Prop} {H : V → V → Prop}
    (f : U ↪ V) (hf : ∀ a b,G a b → H (f a) (f b)) (C : Chain G) :
    (relabelChain f hf C).support = C.support.map f := by
  ext v
  simp only [Chain.support,relabelChain,Finset.mem_image,Finset.mem_map,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨C.node i,⟨i,rfl⟩,hi.2⟩
  · rintro ⟨_,⟨i,rfl⟩,hi⟩
    exact ⟨i,mem_univ _,hi⟩

private theorem relabel_cover {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {G : U → U → Prop} {H : V → V → Prop}
    (f : U ≃ V) (hf : ∀ a b,G a b ↔ H (f a) (f b)) {k B : ℕ}
    (C : Fin k → Chain G) (hdis : Pairwise (fun i j => Disjoint (C i).support (C j).support))
    (hcover : ∀ s t (q : DWalk s t), Allowed G q →
      (q.support.toFinset \ coveredVertices C).card ≤ B) :
    let M := fun i => relabelChain f.toEmbedding (fun a b => (hf a b).mp) (C i)
    Pairwise (fun i j => Disjoint (M i).support (M j).support) ∧
      ∀ s t (q : DWalk s t), Allowed H q →
        (q.support.toFinset \ coveredVertices M).card ≤ B := by
  let M := fun i => relabelChain f.toEmbedding (fun a b => (hf a b).mp) (C i)
  have hcov : coveredVertices M = (coveredVertices C).map f.toEmbedding := by
    ext v
    simp only [coveredVertices,mem_biUnion,mem_univ,true_and,M,relabelChain_support,mem_map]
    constructor
    · rintro ⟨i,u,hu,rfl⟩
      exact ⟨u,⟨i,hu⟩,rfl⟩
    · rintro ⟨u,⟨i,hu⟩,rfl⟩
      exact ⟨i,u,hu,rfl⟩
  constructor
  · intro i j hij
    simpa only [M,relabelChain_support,Finset.disjoint_map] using hdis hij
  · intro s t q hq
    let q' := q.map (DirectedMap.hom f.symm f.symm.injective)
    have hh (x y : V) (he : H x y) : G (f.symm x) (f.symm y) :=
      (hf (f.symm x) (f.symm y)).mpr (by simpa using he)
    have hq' : Allowed G q' := DirectedMap.allowed_map f.symm f.symm.injective hh q hq
    have hsup : q'.support.toFinset.map f.toEmbedding = q.support.toFinset := by
      ext v
      simp only [mem_map,List.mem_toFinset,q',Walk.support_map,List.mem_map]
      constructor
      · rintro ⟨a,⟨b,hb,hab⟩,rfl⟩
        have he : f a = b := by rw [← hab]; exact f.apply_symm_apply b
        exact he.symm ▸ hb
      · intro hv
        exact ⟨f.symm v,⟨v,hv,rfl⟩,f.apply_symm_apply v⟩
    change (q.support.toFinset \ coveredVertices M).card ≤ B
    rw [← hsup,hcov,← Finset.map_sdiff,Finset.card_map]
    exact hcover _ _ q' hq'

structure DecodedCover where
  slots : ℕ
  chains : Vector (List ℕ) slots

/-- A cover of the compact strict-edge core determines the same labelled
chains in the ambient graph and its original uncovered-vertex bound. -/
theorem liftPreparedCover (records : List (ℕ × ℕ)) (total ell : ℕ)
    {p : Prepared} (hp : p.Matches records)
    (bound : ∀ a b, (a,b) ∈ records → a < total ∧ b < total)
    (he : 0 < ell) (hle : ell ≤ total)
    (C : Fin (min ell p.labels.size) → Chain p.graph)
    (hDisjoint : Pairwise (fun i j => Disjoint (C i).support (C j).support))
    (hCover : ∀ s t (q : DWalk s t), Allowed p.graph q →
      (q.support.toFinset \ coveredVertices C).card ≤ p.labels.size / min ell p.labels.size) :
    ∃ A : Fin (min ell p.labels.size) → Chain (edgeGraph (originalEdges total records)),
      Pairwise (fun i j => Disjoint (A i).support (A j).support) ∧
      (∀ i, List.ofFn (fun j => p.label ((C i).node j)) = List.ofFn (fun j => ((A i).node j).val)) ∧
      ∀ s t (q : DWalk s t), Allowed (edgeGraph (originalEdges total records)) q →
        (q.support.toFinset \ coveredVertices A).card ≤ total/ell := by
  let E := originalEdges total records
  let f := coreEquiv hp bound
  have hf := coreEquiv_edges hp bound
  have hone : 1 ≤ total/ell := (Nat.le_div_iff_mul_le he).mpr (by simpa using hle)
  have hN : p.labels.size ≤ total := by
    have hCore : p.labels.size = (edgeVertices E).card := by
      simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_congr f
    exact hCore ▸ (by simpa using Finset.card_le_univ (edgeVertices E))
  have hScale : p.labels.size / min ell p.labels.size ≤ total/ell := by
    by_cases hsmall : ell ≤ p.labels.size
    · simp only [min_eq_left hsmall]
      exact Nat.div_le_div_right hN
    · rw [min_eq_right (by omega : p.labels.size ≤ ell)]
      by_cases hEmpty : p.labels.size=0
      · simp [hEmpty]
      · simpa only [Nat.div_self (Nat.pos_of_ne_zero hEmpty)] using hone
  let M := fun i => relabelChain f.toEmbedding (fun a b => (hf a b).mp) (C i)
  obtain ⟨hMd,hMc⟩ := relabel_cover f hf C hDisjoint hCover
  obtain ⟨hAd,hA⟩ := lift_core_family E M hMd hone (fun s t q hq => (hMc s t q hq).trans hScale)
  exact ⟨fun i => liftChain E (M i),hAd,fun _ => rfl,hA⟩

/-- Check a supplied optimum for the prepared split network, and return
the actual ordered chain lists in the original labels. No certificate is
needed when the strict edge list is empty. -/
def coverFromCertificate (p : Prepared) (ell : ℕ) (prices : Vector ℤ (4*p.labels.size+2))
    (amounts : List ℕ) : Option DecodedCover :=
  if p.labels.size = 0 then some ⟨0,Vector.replicate 0 []⟩
  else
    (Transport.certifiedExtract (min ell p.labels.size) prices p.edges amounts).map fun slots =>
      ⟨_,slots.map (List.map p.label)⟩

/-- The executable cover from the prepared edge list and accepted optimum
certificate satisfies the path budget on the whole original ambient graph.
The witness family records exactly the chains returned by the program. -/
theorem coverFromCertificate_spec (records : List (ℕ × ℕ)) (total ell : ℕ)
    {p : Prepared} (hp : prepare records = some p)
    (bound : ∀ a b, (a,b) ∈ records → a < total ∧ b < total)
    (he : 0 < ell) (hle : ell ≤ total) (prices : Vector ℤ (4*p.labels.size+2)) (amounts : List ℕ)
    (ok : 0 < p.labels.size → SparseCertificate.checkPacked (min ell p.labels.size)
      (min ell p.labels.size) prices p.edges amounts = true) :
    ∃ out, coverFromCertificate p ell prices amounts = some out ∧
      out.slots = min ell p.labels.size ∧
      ∃ C : Fin out.slots → Chain (edgeGraph (originalEdges total records)),
        Pairwise (fun i j => Disjoint (C i).support (C j).support) ∧
        (∀ i : Fin out.slots, out.chains[i.val] = List.ofFn (fun j => ((C i).node j).val)) ∧
        ∀ s t (q : DWalk s t), Allowed (edgeGraph (originalEdges total records)) q →
          (q.support.toFinset \ coveredVertices C).card ≤ total/ell := by
  let E := originalEdges total records
  have hmatch := prepare_sound hp
  let f := coreEquiv hmatch bound
  have hone : 1 ≤ total/ell := (Nat.le_div_iff_mul_le he).mpr (by simpa using hle)
  by_cases hn : p.labels.size = 0
  · let empty : Fin 0 → Chain (coreGraph E) := fun i => i.elim0
    have hcore : ∀ s t (q : DWalk s t), Allowed (coreGraph E) q →
        (q.support.toFinset \ coveredVertices empty).card ≤ total/ell := by
      intro s
      have hs := (f.symm s).isLt
      omega
    obtain ⟨hd,hc⟩ := lift_core_family E empty (fun i => i.elim0) hone hcore
    refine ⟨⟨0,Vector.replicate 0 []⟩,by simp [coverFromCertificate,hn],by simp [hn],
      fun i => liftChain E (empty i),hd,fun i => i.elim0,hc⟩
  · have hpos : 0 < p.labels.size := Nat.pos_of_ne_zero hn
    let k := min ell p.labels.size
    have hk : 0 < k := by omega
    have htop (a b : Fin p.labels.size) (_ : a ≠ b) (hab : p.graph a b) : a < b :=
      hmatch.forward a b hab
    have hEdge (a b : Fin p.labels.size) : (a,b) ∈ p.edges ↔ a ≠ b ∧ p.graph a b :=
      ⟨fun e => ⟨ne_of_lt (hmatch.forward a b e),e⟩,And.right⟩
    obtain ⟨slots,hex,C,hdis,hlists,hcov⟩ := Transport.certifiedExtract_cover
      (Prepared.acyclic hmatch) hk htop prices p.edges amounts hmatch.nodup hEdge (ok hpos)
    obtain ⟨A,hfinalDis,hLabels,hfinal⟩ :=
      liftPreparedCover records total ell hmatch bound he hle C hdis hcov
    refine ⟨⟨k,slots.map (List.map p.label)⟩,by simp [coverFromCertificate,hn,k,hex],
      rfl,A,hfinalDis,?_,hfinal⟩
    intro i
    simp only [Vector.getElem_map,hlists,List.map_ofFn]
    exact hLabels i

end GreedyShortcuts.ChainCoverFlow.SparseInput
