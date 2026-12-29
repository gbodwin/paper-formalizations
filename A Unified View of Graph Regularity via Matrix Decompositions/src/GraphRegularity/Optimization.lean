import GraphRegularity.Objectives
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Dynamic
variable {V : Type} [Fintype V] {r : ℕ}

def resolution (r h : ℕ) := 1 + 2 * r * h

def candidates (D : ℕ) (t : Tree V) (d : V → ℝ) (C : Fin r → Cut V) :=
  dp (g d C) D t

theorem candidates_size (D : ℕ) (t : Tree V) (d : V → ℝ) (C : Fin r → Cut V) :
    (candidates D t d C).card ≤
    (Fintype.card V + 1) * (D + 1) ^ (2*r) := by
  simpa [candidates,Fintype.card_prod,Nat.mul_comm] using dp_size (g d C) D t

theorem representative {d : V → ℝ} (hd : ∀ i, 0 < d i)
    (t : Tree V) (hv : Valid t) (hu : nodes t = univ)
    (C : Fin r → Cut V) (c : Fin r → ℝ) (H : Mat V) {τ W : ℝ}
    (he : ∀ p, H p = ∑ i, if inside (C i) p then c i else 0)
    {D : ℕ} (hD : 0 < D) (prec : 2 * r * (height t : ℝ) * W ≤ D * τ)
    (hc : ∀ i, |c i| * (part d C univ (i,true) * part d C univ (i,false)) ≤ W) (S : Finset V) :
    ∃ T ∈ candidates D t d C, T.card = S.card ∧
      |score (full d H) T - score (full d H) S| ≤ τ := by
  obtain ⟨T,hT,hcard,err⟩ := dp_cover (g d C) D (fun i v => (g_bound hd C i v).1) t hv S
  rw [hu,inter_univ] at hcard
  simp only [hu,inter_univ] at err
  refine ⟨T,hT,hcard,?_⟩
  have hcpl (i) : D * |part d C Tᶜ i - part d C Sᶜ i| ≤ height t * part d C univ i := by
    have hh : part d C Tᶜ i - part d C Sᶜ i = -(part d C T i - part d C S i) := by
      unfold part
      linarith only [sum_compl_add_sum T (g d C i),sum_compl_add_sum S (g d C i)]
    rw [hh,abs_neg]
    exact err i
  have hp : (0:ℝ) < D := by exact_mod_cast hD
  apply le_of_mul_le_mul_left _ hp
  rw [score_eq d C c H he T,score_eq d C c H he S,← sum_sub_distrib]
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hp.le).trans
  rw [mul_sum]
  apply le_trans (b := ∑ _ : Fin r, 2 * (height t:ℝ) * W)
  · apply sum_le_sum
    intro i _
    exact bilinear hp.le (Nat.cast_nonneg _) (part_total hd C T _) (part_total hd C Sᶜ _)
      (err _) (hcpl _) (hc i)
  · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    linarith only [prec]

def signed (maximise : Bool) (x : ℝ) := if maximise then x else -x

def bestSide (A : Mat V) (F : Finset (Finset V)) (ok : ℕ → Prop) (maximise : Bool) :=
  let U := F.filter (fun S => ok S.card)
  if h : U.Nonempty then (U.exists_max_image (fun S => signed maximise (score A S)) h).choose else ∅

theorem optimize (A : Mat V) {d : V → ℝ} (hd : ∀ i, 0 < d i)
    (t : Tree V) (hv : Valid t) (hu : nodes t = univ)
    (C : Fin r → Cut V) (c : Fin r → ℝ) (H : Mat V) {τ E W : ℝ}
    (he : ∀ p, H p = ∑ i, if inside (C i) p then c i else 0)
    {D : ℕ} (hD : 0 < D) (prec : 2 * r * (height t : ℝ) * W ≤ D * τ)
    (hc : ∀ i, |c i| * (part d C univ (i,true) * part d C univ (i,false)) ≤ W) (ha : ∀ S, |rect (A - full d H) S| ≤ E)
    (ok : ℕ → Prop) (maximise : Bool) (S : Finset V) (hs : ok S.card) :
    let T := bestSide A (candidates D t d C) ok maximise
    ok T.card ∧ signed maximise (score A S) ≤ signed maximise (score A T) + (2 * E + τ) := by
  obtain ⟨R,hR,hc',hnear⟩ := representative hd t hv hu C c H he hD prec hc S
  let U := (candidates D t d C).filter (fun X => ok X.card)
  have hr : R ∈ U := mem_filter.mpr ⟨hR,hc'.symm ▸ hs⟩
  have hn : U.Nonempty := ⟨R,hr⟩
  have hb := (U.exists_max_image (fun X => signed maximise (score A X)) hn).choose_spec
  have hop := hb.2 R hr
  have hh (X : Finset V) : |score A X - score (full d H) X| ≤ E := by
    unfold score
    rw [← rect_sub]
    exact ha _
  have hg : signed maximise (score A S) ≤ signed maximise (score A R) + (2*E+τ) := by
    obtain ⟨h1,h2⟩ := abs_le.mp (hh S)
    obtain ⟨h3,h4⟩ := abs_le.mp (hh R)
    obtain ⟨h5,h6⟩ := abs_le.mp hnear
    unfold signed
    split <;> linarith
  unfold bestSide
  dsimp only
  rw [dite_eq_left hn]
  exact ⟨(mem_filter.mp hb.1).2,hg.trans (add_le_add_left hop _)⟩

def solve (A : Mat V) (d : V → ℝ) (τ : ℝ) (find : Mat V → Cut V)
    (t : Tree V) (r : ℕ) (ok : ℕ → Prop) (maximise : Bool) :=
  bestSide A (candidates (resolution r (height t)) t d (fun i : Fin r => Oracle.chosen A d τ find i.val)) ok maximise

theorem corollary17_oracle (A : Mat V) (d : V → ℝ) (τ : ℝ) (find : Mat V → Cut V)
    {B K : ℝ} (hr : 0 < r) (h : Pseudo A d r B) (hm : 0 < mass d) (ht : 0 < τ)
    (enough : B < Real.sqrt r * τ) (hk : 0 ≤ K) (oracle : Oracle.Guarantee find K)
    (t : Tree V) (hv : Valid t) (hu : nodes t = univ)
    (ok : ℕ → Prop) (maximise : Bool) (S : Finset V) (hs : ok S.card) :
    let T := solve A d τ find t r ok maximise
    ok T.card ∧ signed maximise (score A S) ≤ signed maximise (score A T) + (4*K+1)*τ := by
  obtain ⟨he,hc,ha⟩ := Oracle.repair10 A d τ find hr h hm ht enough hk oracle
  rw [show (4*K+1)*τ = 2*(K*(2*τ))+τ by ring]
  let C := fun i : Fin r => Oracle.chosen A d τ find i.val
  have prec : 2 * r * (height t : ℝ) * τ ≤ resolution r (height t) * τ := by
    unfold resolution
    push_cast
    linarith
  refine optimize A h.1 t hv hu C (fun i => Oracle.coeff A d τ find i.val) _ he
    (by unfold resolution; omega) prec (fun i => ?_) ha ok maximise S hs
  apply le_trans _ (hc i i.isLt)
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [sq]
  exact mul_le_mul (part_bound h.1 C univ _).2 (part_bound h.1 C univ _).2
    (part_bound h.1 C univ _).1 hm.le

end GraphRegularity.Dynamic
