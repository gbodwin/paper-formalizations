import Density
noncomputable section
namespace SparseNotes
open Notes Finset
open scoped Classical
variable {V : Type*} [Fintype V]
theorem blocks (A : Mat V V) {P : Parts V} (hp : Partition P) :
    ∑ p ∈ P ×ˢ P, rect A p.1 p.2 = rect A univ univ := by
  rw [sum_product,rect,← sum_parts hp univ]
  simp only [inter_univ]
  refine sum_congr rfl fun U _ => ?_
  unfold rect
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simpa using sum_parts hp univ (A x)

theorem count (G : SimpleGraph V) [DecidableRel G.Adj] :
    rect (adj G) univ univ = 2 * (G.edgeFinset.card:ℝ) := by
  have hr (x : V) : ∑ y, adj G x y = (G.degree x:ℝ) := by
    rw [← G.card_neighborFinset_eq_degree]
    have h : G.neighborFinset x = univ.filter (G.Adj x) := by ext; simp
    rw [h]
    simp [adj,SimpleGraph.adjMatrix_apply,← sum_boole]
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : G.Adj x y <;> simp [hy]
  unfold rect
  simp_rw [hr]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

theorem general_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    {P : Parts V} (hp : Partition P) :
    total (adj G) P ≤ 2 * (G.edgeFinset.card:ℝ) := by
  rw [← count G,← blocks _ hp]
  refine sum_le_sum fun p _ => (disc_le _ _ 0).trans ?_
  obtain ⟨q,hs,ht,hq⟩ := worst (adj G) p 0
  have h (x y : V) : 0 ≤ adj G x y := by
    simp [adj,SimpleGraph.adjMatrix_apply]; split <;> norm_num
  rw [hq, err,zero_mul,zero_mul,sub_zero,rect,abs_of_nonneg
    (sum_nonneg fun x _ => sum_nonneg fun y _ => h x y)]
  refine (sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg ht
    (fun y _ _ => h x y)).trans ?_
  exact sum_le_sum_of_subset_of_nonneg hs fun x _ _ => sum_nonneg fun y _ => h x y

abbrev Vert (N : ℕ) := Fin N × Bool
variable {N : ℕ}
def mate (x : Vert N) : Vert N := (x.1,!x.2)
theorem inj : Function.Injective (@mate N) :=
  Function.LeftInverse.injective (g := mate) (by intro x; simp [mate])
def matching (N : ℕ) : SimpleGraph (Vert N) where
  Adj x y := mate x = y
  symm := ⟨by rintro x y rfl; simp [mate]⟩
  loopless := ⟨by intro x; simp [mate,Prod.ext_iff]⟩

theorem hits (U W : Finset (Vert N)) :
    rect (adj (matching N)) U W = ((U.filter fun x => mate x ∈ W).card:ℝ) := by
  have he (x y : Vert N) : adj (matching N) x y = if mate x = y then 1 else 0 := by
    rw [adj,SimpleGraph.adjMatrix_apply]
    have h : (matching N).Adj x y ↔ mate x = y := Iff.rfl
    simp only [h]
  simp [rect,he,← sum_boole]

theorem per_cell (p : Pair (Vert N)) :
    rect (adj (matching N)) p.1 p.2 ≤ 4 * disc (adj (matching N)) p + 1 := by
  let H := p.1.filter fun x => mate x ∈ p.2
  let d := H.card / 2
  obtain ⟨S,hs,hsd⟩ := exists_subset_card_eq (show d ≤ H.card by unfold d; omega)
  obtain ⟨T,ht,htd⟩ := exists_subset_card_eq (show d ≤ (H \ S).card by
    rw [card_sdiff_of_subset hs,hsd]; unfold d; omega)
  have cols (U : Finset (Vert N)) (h : U ⊆ H) : U.image mate ⊆ p.2 := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp (h hy)).2
  obtain ⟨c,hc⟩ := minimum (adj (matching N)) p
  have test (U : Finset (Vert N)) (h : U ⊆ H) (hu : U.card = d) :
      |((S.filter fun x => mate x ∈ U.image mate).card:ℝ) - c*d*d| ≤
        disc (adj (matching N)) p := by
    have hz := Density.bound (adj (matching N)) (p:=p) (q:=(S,U.image mate))
      (hs.trans (filter_subset _ _)) (cols U h) c
    simpa only [hc,err,hits,card_image_of_injective _ inj,hu,hsd] using hz
  have h1 := le_trans (le_abs_self _) (test S hs hsd)
  have h0 := le_trans (neg_le_abs _) (test T (ht.trans sdiff_subset) htd)
  have hm (x : Vert N) (U : Finset (Vert N)) : mate x ∈ U.image mate ↔ x ∈ U :=
    by simp [mem_image,inj.eq_iff]
  have hz : S.filter (fun x => x ∈ T) = ∅ := by
    ext x
    simp only [mem_filter,notMem_empty,iff_false]
    exact fun h => (mem_sdiff.mp (ht h.2)).2 h.1
  simp only [hm,filter_mem_eq_inter,inter_self,hsd] at h1
  simp only [hm,hz,card_empty,Nat.cast_zero] at h0
  rw [hits]
  have hm' : (H.card:ℝ) ≤ 2 * (d:ℝ) + 1 := by
    exact_mod_cast (show H.card ≤ 2*d+1 by unfold d; omega)
  change (H.card:ℝ) ≤ _
  linarith

theorem mass (N : ℕ) : rect (adj (matching N)) univ univ = 2 * (N:ℝ) := by
  rw [hits]
  simp [Vert,mul_comm]

theorem edges (N : ℕ) [DecidableRel (matching N).Adj] :
    (matching N).edgeFinset.card = N := by
  have h := mass N
  rw [count] at h
  exact_mod_cast (show ((matching N).edgeFinset.card:ℝ) = N by linarith)

theorem obstruction {P : Parts (Vert N)} (hp : Partition P) :
    2 * (N:ℝ) ≤ 4 * total (adj (matching N)) P + (P.card:ℝ)^2 := by
  rw [← mass,← blocks _ hp]
  refine (sum_le_sum fun p _ => per_cell p).trans ?_
  rw [sum_add_distrib,← mul_sum]
  simp [total,sq]

theorem no_uniform_bound (K : ℕ) (P : Parts (Vert (K^2+1))) (hp : Partition P)
    (hk : P.card ≤ K) :
    1/4 * ((matching (K^2+1)).edgeFinset.card:ℝ) <
      total (adj (matching (K^2+1))) P := by
  rw [edges]
  have h := obstruction hp
  have hm : (P.card:ℝ)^2 ≤ (K:ℝ)^2 := by exact_mod_cast Nat.pow_le_pow_left hk 2
  push_cast at h ⊢
  linarith
end SparseNotes
