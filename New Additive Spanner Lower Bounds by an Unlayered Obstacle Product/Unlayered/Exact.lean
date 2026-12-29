import Unlayered.WalkEdges
import Unlayered.Widths

namespace Unlayered.Grid
open SimpleGraph Finset
open scoped Classical ENat

variable {w h r : ℕ} {W : Finset Vec}

theorem exact_forces (hg : Conditions w h r W) (H : SimpleGraph (Cell w h))
    (ha : PairwiseAdditive (graph w h r W) H (pairs hg) 0) :
    H = graph w h r W := by
  apply le_antisymm ha.1
  apply edgeSet_subset_edgeSet.mp
  intro e he
  have hm : e ∈ edges (graph w h r W) := mem_edgeFinset.mpr he
  rw [exact_partition hg] at hm
  obtain ⟨a,_,he⟩ := mem_biUnion.mp hm
  have hd : demand hg a ∈ pairs hg := mem_image.mpr ⟨a,mem_univ _,rfl⟩
  have hp := ha.2 _ hd
  simp only [demand,Nat.cast_zero,add_zero] at hp
  have hb := hp.trans (walk hg a).edist_le
  obtain ⟨q,hq⟩ := exists_walk_of_edist_ne_top (hb.trans_lt (ENat.natCast_lt_top _)).ne
  have hlen := ENat.natCast_le_natCast.mp (hq.le.trans hb)
  have hs := (spec hg a).choose_spec
  have heq : q.mapLe ha.1 = walk hg a :=
    hs.2.2.2.2.2.2.2 _ (by rw [Walk.length_mapLe]; exact hlen.trans hs.2.1.le)
  rw [← heq, Walk.edges_mapLe_eq_edges] at he
  exact q.edges_subset_edgeSet (List.mem_toFinset.mp he)

theorem density (hg : Conditions w h r W) (hr : 2 ∣ r) (hh : 2 ∣ h)
    (hr' : 0 < r) :
    w*h*W.card ≤ 8 * (edges (graph w h r W)).card := by
  have hl := (bounds hg).1
  rw [pair_count] at hl
  have er : 2*(r/2) = r := Nat.mul_div_cancel' hr
  have eh : 2*(h/2) = h := Nat.mul_div_cancel' hh
  apply Nat.le_of_mul_le_mul_right _ hr'
  calc
    _ = 4*(r/2*(h/2)*W.card*w) := by
      calc
        _ = w*(2*(h/2))*W.card*(2*(r/2)) := by rw [er,eh]
        _ = _ := by ring
    _ ≤ 4*(2*(edges (graph w h r W)).card*r) := Nat.mul_le_mul_left _ hl
    _ = _ := by ring

open InnerGrid in
/-- Exact pairwise lower bound, the lower half of cited Theorem 3, in an
arbitrarily-large-size form. V is a finite type with precisely n vertices. -/
theorem exact_lower (p : ℕ → ℕ) (hp : SuperRoot p) (hcap : ∀ n, p n ≤ n*n)
    (b N : ℕ) :
    ∃ (V : Type) (_ : Fintype V), N ≤ Fintype.card V ∧
      ∃ (G : SimpleGraph V) (P : Finset (V × V)), P.card = p (Fintype.card V) ∧
        ∀ H : SimpleGraph V, (edges H).card ≤ b * Fintype.card V → ¬ PairwiseAdditive G H P 0 := by
  let c := 8*(b+1)
  have hc : 2 ≤ c := by unfold c; omega
  have he : 2 ∣ c := by unfold c; omega
  let r := c^102
  have er : 2 ∣ r := dvd_pow he (by decide : 102 ≠ 0)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨K,hK⟩ := widths hc he
  obtain ⟨M,hM⟩ := hp ((r*c)^2)
  obtain ⟨w,h,hh,_,hh',ha,hw,hg,_⟩ := hK (K+M+N+1) (by omega)
  have hw' : 0 < w := by unfold r at hr; omega
  have hwh : h ≤ w := by
    have h₂ : 4 ≤ c^100 :=
      le_trans (by nlinarith : 4 ≤ c^2) (Nat.pow_le_pow_right (by omega) (by decide))
    have := Nat.mul_le_mul_left h h₂
    omega
  let n := w*h
  have hn : h ≤ n := by simpa [n] using Nat.mul_le_mul_right h hw'
  have hnp : 0 < n := by omega
  have hs : (pairs hg).card ≤ p n := by
    have hu : (pairs hg).card ≤ r*c*h := by
      rw [count_pairs]
      have hl := Nat.mul_le_mul (show c^102/2 ≤ r by unfold r; omega)
        (show h/2 ≤ h by omega)
      exact (Nat.mul_le_mul_right c hl).trans (by rw [mul_right_comm])
    have hu' := (Nat.pow_le_pow_left hu 2).trans_eq (mul_pow (r*c) h 2)
    have hsq : h^2 ≤ n := by rw [pow_two]; exact Nat.mul_le_mul_right h hwh
    have hlt := (hu'.trans (Nat.mul_le_mul_left _ hsq)).trans_lt (hM n (by omega))
    by_contra! ht
    exact hlt.not_ge (Nat.pow_le_pow_left ht.le 2)
  have hn' : Fintype.card (Cell w h) = n := size w h
  obtain ⟨P,hP,_,hP'⟩ := exists_subsuperset_card_eq (subset_univ (pairs hg)) hs
    (by simpa only [card_univ,Fintype.card_prod,hn'] using hcap n)
  refine ⟨Cell w h,inferInstance,by omega,graph w h r (W c),P,by rwa [hn'],?_⟩
  intro H he' hadd
  have hG := exact_forces hg H (monotonePairs hadd hP le_rfl)
  rw [hG,hn'] at he'
  have hd := density hg er hh' hr
  rw [InnerGrid.card] at hd
  change n*c ≤ _ at hd
  unfold c at hd
  change _ ≤ b*n at he'
  change n*(8*(b+1)) ≤ 8 * (edges (graph w h r (W c))).card at hd
  have bad := hd.trans (Nat.mul_le_mul_left 8 he')
  linarith only [bad, hnp]

end Unlayered.Grid
