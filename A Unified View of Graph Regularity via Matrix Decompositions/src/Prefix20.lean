import SignedDP20

noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Factors
open GraphRegularity.Dynamic
variable {V : Type} [Fintype V] {l : ℕ}

def bins (l h : ℕ) (B δ : ℝ) := 1 + ⌈4 * (l:ℝ) * h * B / δ⌉₊

theorem optimize_prefix (A Y : Mat V) (u v : Fin l → V → ℝ) {B δ : ℝ}
    (he : ∀ p, Y p = ∑ k, u k p.1 * v k p.2)
    (hb : ∀ k, absMass (u k) * absMass (v k) ≤ B)
    (hd : 0 < δ) (near : ∀ C, |rect (A-Y) C| ≤ δ/4)
    (t : Dynamic.Tree V) (ht : Valid t) (hu : nodes t = univ)
    (ok : ℕ → Prop) (b : Bool) (S : Finset V) (hs : ok S.card) :
    let D := bins l (height t) B δ
    let T := bestSide A (dp (feature u v) D t) ok b
    ok T.card ∧ signed b (Dynamic.score A S) ≤ signed b (Dynamic.score A T) + δ := by
  let D := bins l (height t) B δ
  have hd' : 0 < (D:ℝ) := by unfold D bins; positivity
  have prec : 4 * (l:ℝ) * height t * B ≤ D * δ := by
    rw [← div_le_iff₀ hd]
    apply le_trans (Nat.le_ceil _)
    unfold D bins
    push_cast
    linarith
  obtain ⟨R,hR,hc,hnear⟩ := represent u v Y he hb t ht hu D S
  have hh : |Dynamic.score Y S - Dynamic.score Y R| ≤ δ/2 :=
    le_of_mul_le_mul_left (by linarith only [prec,hnear]) hd'
  let U := (dp (feature u v) D t).filter (fun X => ok X.card)
  have hr : R ∈ U := mem_filter.mpr ⟨hR,hc.symm ▸ hs⟩
  have hn : U.Nonempty := ⟨R,hr⟩
  have top := (U.exists_max_image (fun X => signed b (Dynamic.score A X)) hn).choose_spec
  have a (X : Finset V) : |Dynamic.score A X - Dynamic.score Y X| ≤ δ/4 := by
    unfold Dynamic.score
    rw [← rect_sub]
    exact near _
  have hg : signed b (Dynamic.score A S) ≤ signed b (Dynamic.score A R) + δ := by
    obtain ⟨h1,h2⟩ := abs_le.mp (a S)
    obtain ⟨h3,h4⟩ := abs_le.mp (a R)
    obtain ⟨h5,h6⟩ := abs_le.mp hh
    unfold signed
    split <;> linarith only [h1,h2,h3,h4,h5,h6]
  unfold bestSide
  dsimp only
  rw [dite_eq_left hn]
  exact ⟨(mem_filter.mp top.1).2,hg.trans (add_le_add_left (top.2 R hr) _)⟩

theorem original_projection [Nonempty V] (A : Mat V) {d : V → ℝ} {r : ℕ} {B δ : ℝ}
    (hr : 0 < r) (hp : Pseudo A d r B) (hd : 0 < δ)
    (enough : B ≤ Real.sqrt r * (δ/4)) :
    ∃ i < r, ∃ l ≤ i, ∃ u v : Fin l → V → ℝ,
      let Y := full d (output A d i)
      let D := bins l (height (tree V)) B δ
      (∀ p, Y p = ∑ k, u k p.1 * v k p.2) ∧
      (∀ k, absMass (u k) * absMass (v k) ≤ B) ∧
      (∀ C, |rect (A-Y) C| ≤ δ/4) ∧
      (∀ t, (dp (feature u v) D t).card ≤ (Fintype.card V+1) * (D+1)^(4*l)) ∧
      ∀ (ok : ℕ → Prop) (b : Bool) (S : Finset V), ok S.card →
        let T := bestSide A (dp (feature u v) D (tree V)) ok b
        ok T.card ∧ signed b (Dynamic.score A S) ≤ signed b (Dynamic.score A T) + δ := by
  obtain ⟨i,hi,hs⟩ := small_step (input A d) (atom d) r hr
  obtain ⟨l,hl,u,v,he,hb⟩ := factorize A (pseudo_mono A hp hi.le)
  have near (C) : |rect (A-full d (output A d i)) C| ≤ δ/4 := by
    apply le_of_mul_le_mul_right _ (show 0 < Real.sqrt r by positivity)
    apply (mul_le_mul_of_nonneg_right (lemma7 A hp.1 i C) (Real.sqrt_nonneg _)).trans
    rw [mul_assoc,mul_comm (δ/4)]
    exact (mul_le_mul_of_nonneg_left hs (mass_nn hp.1)).trans (hp.2.trans enough)
  have tree_ok := (balanced (V:=V)).choose_spec
  refine ⟨i,hi,l,hl,u,v,he,hb,near,fun t => ?_,
    optimize_prefix A _ u v he hb hd near _ tree_ok.2.1 tree_ok.1⟩
  apply (dp_size (feature u v) _ t).trans_eq
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  rw [show l*2*2 = 4*l by omega]

end GraphRegularity.Factors
