import RestorableShortestPaths.PreserverAttachment

/-! Existential tightness of the one- and two-fault sourcewise preserver
bounds. Every subgraph preserving all the required distances must contain
the indicated edges, regardless of its tiebreaking or construction. -/
namespace RestorableShortestPaths.PreserverLower
open AppendixTree Attachment
variable {ds : List ℕ} {σ χ : ℕ}

def nameEquiv (ds : List ℕ) : Vertex ds ≃ ↥(PreserverLower.nodes ds) :=
  ⟨fun u => ⟨u.val.reverse,u.2⟩,fun w => ⟨w.val.reverse,by simp⟩,
    fun u => Subtype.ext (List.reverse_reverse _),fun w => Subtype.ext (List.reverse_reverse _)⟩

instance (ds : List ℕ) : Fintype (Vertex ds) := Fintype.ofEquiv _ (nameEquiv ds).symm

abbrev Net (ds : List ℕ) (σ χ : ℕ) := Point (Vertex ds) σ χ
def terminal (u : Vertex ds) : Prop := ∃ p : Leaf ds, tip p=u
def network (ds : List ℕ) (σ χ : ℕ) : Graph (Net ds σ χ) := graph (treeOn ds) terminal σ χ
def sources (seed : Leaf ds) (σ χ : ℕ) : Finset (Net ds σ χ) :=
  Finset.univ.image fun i => inside i (root seed)

theorem prefix_length (p q : Leaf ds) {r : Route (Vertex ds)}
    (h : Walk ((treeOn ds).without (deleted p)) (root p) (tip q) r) :
    (word q).length ≤ r.length := by
  have fw := forget_walk p h
  obtain ⟨v,hv⟩ := fw.reach.shortest
  have eq := from_root_unique (hv.walk.mono (tree.without_sub _)) hv.simple
  have hl := hv.min _ fw
  change v=rev (toRoot (word q).reverse) at eq
  simpa only [eq,rev_length,root_length,List.length_reverse,List.length_map] using hl

theorem forced_edge (seed p : Leaf ds) (i : Fin σ) (x : Fin χ) (H : Graph (Net ds σ χ))
    (pr : Preserver (network ds σ χ) H (sources seed σ χ) Finset.univ ds.length) :
    H.adj (inside i (tip p)) (outside x) := by
  let G := network ds σ χ
  let F : Route (Net ds σ χ) := (deleted p).map (arcIn i)
  let s : Net ds σ χ := inside i (root p)
  let t : Net ds σ χ := outside x
  have hs : s ∈ sources seed σ χ := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,by rfl⟩
  have lv : Valid G F := lift_valid _ _ (legal p)
  have bud : F.length ≤ ds.length := by simpa [F,deleted,faults] using label_budget p
  obtain ⟨q,hq,lq⟩ := own p
  have w : Walk (G.without F) s t (q.map (arcIn i)++[(inside i (tip p),outside x)]) :=
    (lift i _ hq).append (.single ((bridge_adj ..).mpr ⟨p,rfl⟩))
  obtain ⟨g,hg⟩ := w.reach.shortest
  have eq := pr.2 F lv bud s hs t (Finset.mem_univ _)
  rw [hg.distance] at eq
  have hr : Reach (H.without F) s t := by
    by_contra hn
    rw [distance_unreachable hn] at eq; contradiction
  obtain ⟨r,hr'⟩ := hr.shortest
  rw [hr'.distance] at eq
  have le := hg.min _ w
  rw [←Option.some.inj eq] at le
  simp only [List.length_append,List.length_map,List.length_singleton,lq] at le
  obtain ⟨u,b,y,rest,⟨z,rfl⟩,hb,er,tail⟩ := first (J:=treeOn ds) (L:=terminal) r (hr'.walk.mono (Subgraph.without pr.1 F))
  rw [er,List.length_append,List.length_map,List.length_cons] at le
  have hz := shortest_forces p z hb (by omega)
  subst z
  have lb := prefix_length p p hb
  have empty : rest=[] := List.length_eq_zero_iff.mp (by omega)
  subst rest
  have hy : y=x := Sum.inr.inj tail.nil_eq
  subst y
  have hm : (inside i (tip p),outside x) ∈ r := er ▸ List.mem_append_right _ List.mem_cons_self
  exact (H.without_sub F) (hr'.walk.mem_adj hm)

theorem exact_lower (seed : Leaf ds) (σ χ : ℕ) :
    let G := network ds σ χ
    let S := sources seed σ χ
    S.card=σ ∧ ∀ H, Preserver G H S Finset.univ ds.length → σ*ds.prod*χ ≤ (edges H).card := by
  classical
  intro G S
  constructor
  · have inj : Function.Injective (fun i : Fin σ => inside (χ:=χ) i (root seed)) :=
      fun i j h => congrArg Prod.fst (Sum.inl.inj h)
    simp [S,sources,Finset.card_image_of_injective _ inj]
  · intro H pr
    let key : Lower.Pairs ds σ χ → Sym2 (Net ds σ χ) := fun z =>
      s(inside z.1 (tip (Lower.leafOf z.2.1)),outside z.2.2)
    have inj : Function.Injective key := by
      rintro ⟨i,u,x⟩ ⟨j,v,y⟩ he
      rcases Sym2.eq_iff.mp he with hh|hh
      · obtain ⟨rfl,eq⟩ := Prod.mk.inj (Sum.inl.inj hh.1)
        obtain rfl := Sum.inr.inj hh.2
        have heq := congrArg Leaf.word (tip_inj eq)
        simp only [Lower.leafOf_word] at heq
        obtain rfl := Subtype.ext heq
        rfl
      · cases hh.1
    have h := Finset.card_le_card (show Finset.univ.image key ⊆ edges H by
      intro a ha
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp ha
      exact mem_edges.mpr (forced_edge seed _ _ _ H pr))
    rw [Finset.card_image_of_injective _ inj] at h
    simpa [Lower.Pairs,terminals_card,Nat.mul_assoc] using h

/-- For f=1 this is the tight n^(3/2) σ^(1/2) obstruction in Theorem 24.
For f=2 it is the tight n^(5/3) σ^(1/3) obstruction in Theorem 25. -/
theorem lower_rate (σ f t : ℕ) (ht : 2 ≤ t) (seed : Leaf (List.replicate f t)) :
    let ds := List.replicate f t
    let χ := σ*(2*f+1)*t^(f+1)
    let n := Fintype.card (Net ds σ χ)
    let S := sources seed σ χ
    let G := network ds σ χ
    χ ≤ n ∧ n ≤ 2*χ ∧ S.card=σ ∧ ∀ H, Preserver G H S Finset.univ f →
      n^(2*f+1)*σ ≤ (4*(2*f+1)*(edges H).card)^(f+1) := by
  intro ds χ n S G
  have nv : n=σ*(PreserverLower.nodes ds).card+χ := by
    have he : Fintype.card (Vertex ds)=(PreserverLower.nodes ds).card := by
      exact (Fintype.card_congr (nameEquiv ds)).trans (Fintype.card_coe _)
    simp [n,he]
  have hb : σ*(PreserverLower.nodes ds).card ≤ χ := by
    simpa [χ,Nat.mul_assoc] using Nat.mul_le_mul_left σ (node_count t f (by omega))
  obtain ⟨sc,low⟩ := exact_lower seed σ χ
  refine ⟨by omega,by omega,sc,?_⟩
  intro H pr
  have hh := low H (by simpa using pr)
  simp only [List.prod_replicate] at hh
  exact Lower.power_lower σ (2*f+1) t f χ n _ (by omega) rfl (by omega) hh

def seed {t : ℕ} (ht : 1≤t) : (f : ℕ) → Leaf (List.replicate f t)
  | 0 => .stop
  | f+1 => .branch ⟨0,by omega⟩ (seed ht f)

theorem lower_cofinal {σ : ℕ} (hσ : 1≤σ) (f N : ℕ) :
    ∃ t : ℕ, ∃ ht : 2≤t,
    let ds := List.replicate f t
    let χ := σ*(2*f+1)*t^(f+1)
    let G := network ds σ χ
    let n := Fintype.card (Net ds σ χ)
    let S := sources (seed (t := t) (by omega) f) σ χ
    N ≤ n ∧ S.card=σ ∧ ∀ H, Preserver G H S Finset.univ f →
      n^(2*f+1)*σ ≤ (4*(2*f+1)*(edges H).card)^(f+1) := by
  let t := max 2 N
  have ht : 2≤t := Nat.le_max_left ..
  refine ⟨t,ht,?_⟩
  have h := lower_rate σ f t ht (seed (t:=t) (show 1≤t by omega) f)
  have hpow := Nat.pow_le_pow_right (show 0<t by omega) (show 1≤f+1 by omega)
  have hB : 1 ≤ σ*(2*f+1) := Nat.mul_pos (by omega) (by omega)
  have hn : N ≤ t := Nat.le_max_right ..
  have h₁ : N ≤ t^(f+1) := hn.trans (by simpa only [pow_one] using hpow)
  have h₂ : t^(f+1) ≤ σ*(2*f+1)*t^(f+1) := by simpa only [one_mul] using Nat.mul_le_mul_right _ hB
  exact ⟨h₁.trans (h₂.trans h.1),h.2.2⟩

end RestorableShortestPaths.PreserverLower
