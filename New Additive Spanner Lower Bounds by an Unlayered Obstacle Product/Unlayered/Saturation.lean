import Unlayered.BoundedBalls
namespace Unlayered.Stretch
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {G : SimpleGraph V} {x y : V} {k d : ℕ}

def loose (G : SimpleGraph V) (d : ℕ) := univ.filter fun x => degreeAt G x < d

theorem capped (V : Type) [Fintype V] (d k : ℕ) (hk : 1 ≤ k) :
    ∃ G : SimpleGraph V, Long G k ∧ Bounded G d ∧ (loose G d).card ≤ (d+1)^k := by
  let S := univ.filter (fun H : SimpleGraph V => Long H k ∧ Bounded H d)
  have hb : Bounded (⊥ : SimpleGraph V) d := by intro x; simp [degreeAt,around]
  have hS : S.Nonempty := ⟨⊥,mem_filter.mpr ⟨mem_univ _,empty_long V k,hb⟩⟩
  obtain ⟨G,hg,hmax⟩ := exists_max_image S (fun H => (edges H).card) hS
  obtain ⟨hl,hd⟩ := (mem_filter.mp hg).2
  refine ⟨G,hl,hd,?_⟩
  rcases (loose G d).eq_empty_or_nonempty with he|⟨y,hy⟩
  · rw [he,card_empty];exact Nat.zero_le _
  refine (card_le_card ?_).trans (ball_size hd y k)
  intro x hx
  by_contra h
  have hfar : ∀ p : G.Walk x y, k < p.length := fun p =>
    lt_of_not_ge fun h' => h (walk_mem p h')
  have hxy : x ≠ y := by
    rintro rfl
    exact h (center (mem_univ _) _ _)
  have hn : ¬G.Adj x y := by
    intro e
    have h' := hfar e.toWalk
    simp at h'
    omega
  have h' : G ⊔ edge x y ∈ S := mem_filter.mpr ⟨mem_univ _,long_insert hl hfar,
    bounded_insert hd (mem_filter.mp hx).2 (mem_filter.mp hy).2⟩
  have hlt : edges G ⊂ edges (G ⊔ edge x y) := by
    constructor
    · intro e hm
      exact (in_edges ..).mpr (edgeSet_mono le_sup_left ((in_edges ..).mp hm))
    · intro he
      have he' : (G ⊔ edge x y).Adj x y :=
        (sup_adj ..).mpr (.inr ((edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩,hxy⟩))
      exact hn ((in_edges G s(x,y)).mp (he ((in_edges ..).mpr he')))
  exact (card_lt_card hlt).not_ge (hmax _ h')

theorem heavy [DecidableEq V] (G : SimpleGraph V) (d : ℕ) :
    (univ \ loose G d).card*d ≤ 2*(edges G).card := by
  let A := univ \ loose G d
  have hh (v : V) (h : v ∈ A) : d ≤ degreeAt G v := by
    exact le_of_not_gt fun h' => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨mem_univ _,h'⟩)
  have hm := sum_le_sum (s := A) hh
  rw [sum_const,smul_eq_mul] at hm
  exact hm.trans ((sum_le_sum_of_subset_of_nonneg (subset_univ A)
    (fun _ _ _ => Nat.zero_le _)).trans (sum_bound G))

theorem dense (b k n : ℕ) (hk : 1 ≤ k) (hn : 4*(4*(b+1)+1)^k ≤ n) :
    ∃ G : Graph n, Long G k ∧ b*n < (edges G).card := by
  let d := 4*(b+1)
  obtain ⟨G,hg,_,hs⟩ := capped (Fin n) d k hk
  refine ⟨G,hg,?_⟩
  have hh := heavy G d
  have ht := card_sdiff_add_card_eq_card (subset_univ (loose G d))
  rw [card_univ,Fintype.card_fin] at ht
  have hp : 0 < (d+1)^k := by positivity
  change 4*(d+1)^k ≤ n at hn
  have he : n ≤ 2*(univ \ loose G d).card := by omega
  have hm := Nat.mul_le_mul_right (2*(b+1)) he
  change (univ \ loose G d).card*(4*(b+1)) ≤ 2*(edges G).card at hh
  linarith only [hh,hm,hn,hp]

theorem obstruct (h : Long G k) (m : ℕ) (hm : m ≤ k)
    (H : SimpleGraph V) (hs : Multiplicative G H m) : (edges G).card ≤ (edges H).card := by
  have he : G ≤ H := forced h ⟨hs.1,fun s t hr => (hs.2 s t hr).trans
    (mul_le_mul_of_nonneg_right (ENat.natCast_le_natCast.mpr hm) (by simp))⟩
  exact card_le_card fun e he' =>
    (in_edges ..).mpr (edgeSet_mono he ((in_edges ..).mp he'))

end
end Unlayered.Stretch
