import MLWAS.Approx
namespace MLWAS
open Finset
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] {G : Graph V} {U C : Finset V} {A : Family V}
  {H : Edges V} {t : ℕ} {x y : V}


theorem Phase.spoke (p : Phase G t U A H) (hc : C ∈ A) (hx : x ∈ C) :
    ∃ z, s(x,z) ∈ H := by
  induction p with
  | stop => simp at hc
  | @step U D A H a h _ _ ih =>
    rcases mem_insert.mp hc with rfl|m
    · refine ⟨a,mem_union_left _ ?_⟩
      rw [Sym2.eq_swap]
      exact in_stars (mem_insert_self ..) hx (mem_filter.mp (h hx)).2
    · obtain ⟨b,hb⟩ := ih m
      exact ⟨b,mem_union_right _ hb⟩

theorem construct_hits (G : Graph V) (S : Finset V) (ht : 0 < t)
    (h : s(x,y) ∈ G.E) : ∃ z, s(x,z) ∈ construct G S ht := by
  have p : Phase G t univ (initial G ht) (seed G ht) := (cluster G univ ht).choose_spec.choose_spec
  obtain ⟨sub,diam,miss⟩ := p.valid
  have ready : Ready G (initial G ht) (seed G ht) :=
    ⟨sub,diam,fun a => miss a (mem_univ _)⟩
  have m := (run_spec ready (pairs S) (S := S)
    fun _ ha => mem_product.mp (mem_filter.mp (mem_toList.mp ha)).1).1.1
  by_cases e : s(x,y) ∈ seed G ht
  · exact ⟨_,m e⟩
  obtain ⟨C,hc,hx⟩ := ready.miss x y h e
  obtain ⟨z,hz⟩ := p.spoke hc hx
  exact ⟨z,m hz⟩

def star (a : V) : Graph V where
  E := (univ.erase a).image fun b => s(a,b)
  w _ := 1
  W := 1
  loopless x h := by
    obtain ⟨b,hb,e⟩ := mem_image.mp h
    have n := (mem_erase.mp hb).1
    rcases Sym2.eq_iff.mp e with h|h <;> exact n (h.2.trans h.1.symm)
  bounds _ _ := ⟨le_rfl,le_rfl⟩

def demands (a b : V) (i : ℕ) := if i = 0 then univ else ({a,b} : Finset V)

theorem nested_star (a b : V) : Antitone (demands a b) := by
  intro i j h
  unfold demands
  split <;> split <;> first | exact subset_univ _ | exact Subset.rfl | omega

def benchmark (a b : V) (i : ℕ) := if i = 0 then (star a).E else {s(a,b)}

theorem spoke {a b : V} (h : b ≠ a) : s(a,b) ∈ (star a).E :=
  mem_image.mpr ⟨b,mem_erase.mpr ⟨h,mem_univ _⟩,rfl⟩

theorem benchmark_ok {a b : V} (h : b ≠ a) (L : ℕ) :
    Feasible (network (star a) 2 (demands a b) (nested_star a b)) L (benchmark a b) ∧
    cost L (benchmark a b) ≤ Fintype.card V + L := by
  have sub : ({s(a,b)} : Edges V) ⊆ (star a).E := singleton_subset_iff.mpr (spoke h)
  constructor
  · constructor
    · intro i _
      by_cases hi : i = 0
      · rw [benchmark,ite_eq_left hi]
        exact ⟨Subset.rfl,fun _ _ _ _ _ p => ⟨_,p,Nat.le_add_right ..⟩⟩
      change Spans (star a) _ 2 (demands a b i)
      rw [benchmark,demands,ite_eq_right hi,ite_eq_right hi]
      have ok : Covers (star a) {s(a,b)} 2 a b :=
        fun _ _ => ⟨_,Walk.edge (mem_singleton_self _),by simp [star]⟩
      refine ⟨sub,?_⟩
      intro u hu v hv
      simp only [mem_insert,mem_singleton] at hu hv
      rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;>
        first | exact Covers.self | exact ok | exact ok.rev
    · intro i j hij _
      unfold benchmark
      split <;> split <;> first | exact sub | exact Subset.rfl | omega
  · induction L with
    | zero => simp [cost]
    | succ L ih =>
      unfold cost at ih ⊢
      rw [sum_range_succ]
      cases L with
      | zero =>
        have le : (star a).E.card ≤ Fintype.card V :=
          card_image_le.trans (card_le_univ _)
        simpa [benchmark] using le.trans (Nat.le_add_right _ 1)
      | succ L =>
        simp only [benchmark,Nat.succ_ne_zero,↓reduceIte,card_singleton] at *
        omega

/-- The original dyadic construction using the printed threshold. -/
def original (a b : V) (i : ℕ) : Edges V :=
  if h : 0 < printed (star a) (demands a b i) then
    construct (star a) (demands a b i) h else ∅

omit [Fintype V] in
theorem round_subset {E : Type} {L i k : ℕ} (f : ℕ → Finset E)
    (hk : k ∈ range (depth L)) (up : i < 2^k) : f (first k) ⊆ rounding L f i :=
  fun _ he => mem_biUnion.mpr ⟨k,mem_filter.mpr ⟨hk,up⟩,he⟩

theorem star_witness {a b : V} (h : b ≠ a) (L : ℕ) :
    Feasible (network (star a) 2 (demands a b) (nested_star a b)) L (benchmark a b) ∧
    cost L (benchmark a b) ≤ Fintype.card V + L ∧
    Fintype.card V * L ≤ 2 * cost L (rounding L (original a b)) := by
  refine ⟨(benchmark_ok h L).1,(benchmark_ok h L).2,?_⟩
  have eachLevel : ∀ i ∈ range L, Fintype.card V ≤
      2*(rounding L (original a b) i).card := by
    intro i hi
    obtain ⟨k,hk,_,up⟩ := cover_round (mem_range.mp hi)
    have inc : original a b (first k) ⊆ rounding L (original a b) i :=
      round_subset _ hk up
    apply le_trans _ (Nat.mul_le_mul_left 2 (card_le_card inc))
    rw [← card_univ]
    apply incident
    intro x _
    have pos : 0 < (demands a b (first k)).card := card_pos.mpr
      ⟨a,by unfold demands; split <;> simp⟩
    have ht : 0 < printed (star a) (demands a b (first k)) := by
      apply Nat.ceil_pos.mpr
      apply Real.sqrt_pos_of_pos
      simpa only [star,Nat.cast_one,mul_one] using (Nat.cast_pos (α := ℝ)).mpr pos
    rw [original,dite_eq_left ht]
    by_cases hx : x = a
    · subst x
      exact construct_hits _ _ _ (spoke h)
    exact construct_hits _ _ _ (by rw [Sym2.eq_swap]; exact spoke hx)
  have e := sum_le_sum eachLevel
  rw [← mul_sum,sum_const,card_range,smul_eq_mul,Nat.mul_comm L] at e
  exact e

end
end MLWAS
