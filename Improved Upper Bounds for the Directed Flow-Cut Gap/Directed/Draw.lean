import Directed.Sample
namespace Directed.Witness
open Finset
variable {V J K : Type} [Fintype V] [Fintype J] [DecidableEq V]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {G : V → V → Prop} {M B : K} {pair : J → V × V}
    {U : Finset V} {w d : J → V → K}

def hit (U : Finset V) (w d : V → K) (t : K) :=
  U.filter fun x => d x ≤ t ∧ t < d x + w x
def covers (H : Finset (V × V)) (d : V → K) (t : K) :=
  H.filter fun p => d p.1 ≤ t ∧ t < d p.2

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem expected {X : Type} (S : Finset X) (T : Finset K) (μ : K → K)
    (P : K → X → Prop) [∀ t x, Decidable (P t x)] :
    ∑ t ∈ T, μ t * ((S.filter (P t)).card:K) =
      ∑ x ∈ S, ∑ t ∈ T, if P t x then μ t else 0 := by
  rw [sum_comm (s := S)]
  exact sum_congr rfl fun t _ => by rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]

omit [DecidableEq V] in
theorem draw {u f : V → K} {a b : V} (hu : ∀ x, 0 ≤ u x) (hf : Label G u f a b)
    (U : Finset V) (H : Finset (V × V)) :
    ∃ (T : Finset K) (μ : K → K), (∀ t ∈ T, 0 ≤ t ∧ t < 1 ∧ 0 < μ t) ∧
      ∑ t ∈ T, μ t = 1 ∧
      ∑ t ∈ T, μ t * ((hit U u f t).card:K) ≤ ∑ x ∈ U, u x ∧
      ∑ t ∈ T, μ t * ((covers H f t).card:K) = ∑ p ∈ H, gain f p.1 p.2 := by
  let g x := min 1 (f x + u x)
  let S := univ.image f ∪ univ.image g
  have sf (x) : f x ∈ S := mem_union_left _ (mem_image_of_mem f (mem_univ x))
  have sg (x) : g x ∈ S := mem_union_right _ (mem_image_of_mem g (mem_univ x))
  have hs : ∀ x ∈ S, 0 ≤ x ∧ x ≤ 1 := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · obtain ⟨y,_,rfl⟩ := mem_image.mp h
      exact ⟨hf.lo y,hf.hi y⟩
    · obtain ⟨y,_,rfl⟩ := mem_image.mp h
      exact ⟨le_min zero_le_one (add_nonneg (hf.lo _) (hu _)),min_le_left _ _⟩
  obtain ⟨T,μ,ht,hm,hp⟩ := sample S hs
  refine ⟨T,μ,ht,hm,?_,?_⟩
  · unfold hit
    rw [expected U T μ (fun t x => f x ≤ t ∧ t < f x + u x)]
    apply sum_le_sum
    intro x _
    refine le_trans (b := max 0 (g x - f x)) ?_
      (max_le (hu _) (sub_le_iff_le_add'.mpr (min_le_right _ _)))
    rw [← hp _ (sf x) _ (sg x)]
    exact le_of_eq (sum_congr rfl fun t h => by simp [g,(ht t h).2.1])
  · unfold covers
    rw [expected H T μ (fun t p => f p.1 ≤ t ∧ t < f p.2)]
    exact sum_congr rfl fun p _ => hp _ (sf _) _ (sf _)

omit [DecidableEq V] in
theorem pick (valid : Valid G pair U w B)
    (hd : ∀ i, Label G (w i) (d i) (pair i).1 (pair i).2)
    (hw : 0 < mass U w) (hm : 0 < M)
    (H : Finset (V × V)) (hH : H.Nonempty)
    (hs : ∀ p ∈ H, M ≤ value d p.1 p.2) :
    ∃ j t, ((hit U (w j) (d j) t).card:K)*H.card*M <
      2*mass U w*(covers H (d j) t).card := by
  have hg : (H.card:K)*M ≤ ∑ j, ∑ p ∈ H, gain (d j) p.1 p.2 := by
    rw [sum_comm]
    simpa only [value,sum_const,nsmul_eq_mul] using sum_le_sum hs
  have he : ∑ j, (∑ x ∈ U, w j x) * H.card * M <
      ∑ j, 2*mass U w*(∑ p ∈ H, gain (d j) p.1 p.2) := by
    rw [← sum_mul,← sum_mul,← mul_sum]
    have hn := card_pos.mpr hH
    change mass U w * H.card * M < _
    exact lt_of_lt_of_le (by linarith only [show 0 < mass U w * H.card * M by positivity])
      (mul_le_mul_of_nonneg_left hg (show 0 ≤ 2*mass U w by positivity))
  obtain ⟨j,_,hj⟩ := exists_lt_of_sum_lt he
  obtain ⟨T,μ,ht,_,hc,heq⟩ := draw (valid.nn j) (hd j) U H
  have hi := lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)) hm.le) hj
  rw [← heq,sum_mul,sum_mul,mul_sum] at hi
  obtain ⟨t,ht',he'⟩ := exists_lt_of_sum_lt hi
  refine ⟨j,t,lt_of_mul_lt_mul_left ?_ (ht t ht').2.2.le⟩
  linarith only [he']
end Directed.Witness
