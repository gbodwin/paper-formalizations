import Lift18
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Compress
variable {L J : Type} [Fintype L] [Fintype J]

theorem sub_tests (A B : Mat L) (C : J × J → Cut L) :
    tests (A - B) C ≤ tests A C + tests B C := by
  unfold tests
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro b _
  rw [rect_sub]
  exact abs_sub _ _

theorem smooth (A : Mat L) {u : L → ℝ} (hu : ∀ i, 0 < u i) (g : L → J)
    (H : Mat L) (const : ∀ p q : L × L, g p.1 = g q.1 → g p.2 = g q.2 → H p = H q)
    {η : ℝ} (h : ∀ C, |rect (A-full u H) C| ≤ η) :
    ∀ C, |rect (A - full u (averaged A u g)) C| ≤ 2 * η := by
  intro C
  let E := A - full u H
  rw [average_identity A g hu const,rect_sub]
  -- Sum over the finite label type using the transfer identity.
  rw [transfer E g hu C]
  obtain ⟨D,hD⟩ := round_two E (fun i => frac u g C.1 (g i)) (fun j => frac u g C.2 (g j))
    (fun i => frac_bounds g hu C.1 _) (fun j => frac_bounds g hu C.2 _)
  exact (abs_sub _ _).trans ((add_le_add (h C) (hD.trans (h D))).trans_eq (by ring))

theorem smooth_tests (A : Mat L) {u : L → ℝ} (hu : ∀ i, 0 < u i) (g : L → J)
    (H : Mat L) (const : ∀ p q : L × L, g p.1 = g q.1 → g p.2 = g q.2 → H p = H q)
    {η : ℝ} (h : ∀ C, Within g C → tests (A-full u H) C ≤ η) :
    ∀ C, Within g C → tests (A - full u (averaged A u g)) C ≤ 2 * η := by
  intro C hc
  let E := A - full u H
  rw [average_identity A g hu const]
  exact (sub_tests E _ C).trans ((add_le_add (h C hc)
    ((averaged_tests E hu g hc).trans (h _ (cells_within g)))).trans_eq (by ring))

theorem many {i n : ℕ} (hi : i ≤ n) {E : Mat L} {δ : ℝ} (hd : 0 ≤ δ)
    (h : ∀ C, |rect E C| ≤ δ) (C : Label i × Label i → Cut L) :
    tests E C ≤ ((4:ℝ)^n)^2 * δ := by
  apply (sum_le_sum (s := univ) (fun b _ => h (C b))).trans
  rw [sum_const,card_univ,Fintype.card_prod,label_card,nsmul_eq_mul]
  push_cast
  rw [← sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hi) 2) hd

abbrev Plan (L : Type) [Fintype L] (n : ℕ) :=
  Σ i : Fin (n+1), Grid L × (L → Label i.val)

variable [Nonempty L] {n : ℕ}

def build (G : Graph L) (p : Plan L n) := G.coarse p.2.2 (guess_pos p.2.1)

def valid (G : Graph L) (η : ℝ) (strong : Bool) (p : Plan L n) :=
  let E := G.adj - (build G p).adj
  if strong then ∀ C, Within p.2.2 C → tests E C ≤ 14*η
  else ∀ C, |rect E C| ≤ 8*η

def plans (G : Graph L) (η : ℝ) (strong : Bool) (n : ℕ) : Finset (Plan L n) :=
  univ.filter (valid G η strong)

theorem weak_plans (G : Graph L) {k : ℕ} (hk : 0 < k) {η B : ℝ}
    (he : B ≤ Real.sqrt k * η) (q : Grid L) (Y : Mat L)
    (hy : Pseudo Y (guess q) k (3*B)) (near : ∀ C, |rect (G.adj-Y) C| ≤ η) :
    (plans G η false k).Nonempty := by
  obtain ⟨i,hi,g,hg,h⟩ := theorem11 Y hk hy
  refine ⟨⟨⟨i,by omega⟩,q,g⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  change ∀ C, |rect (G.adj-full (guess q) (averaged G.adj (guess q) g)) C| ≤ 8*η
  rw [show 8*η = 2*(4*η) by ring]
  apply smooth G.adj (guess_pos q) g _ hg
  intro C
  have e : |rect (Y - full (guess q) (output Y (guess q) i)) C| ≤ 3*η :=
    le_of_mul_le_mul_right (by linarith only [h C,he]) (by positivity : 0 < Real.sqrt k)
  have a := near C
  rw [rect_sub] at a e ⊢
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp a).1,(abs_le.mp e).1],
    by linarith only [(abs_le.mp a).2,(abs_le.mp e).2]⟩

theorem strong_plans (G : Graph L) {k : ℕ} (hk : 0 < k) {η δ B : ℝ} (hd : 0 ≤ δ)
    (he : B ≤ Real.sqrt k * η) (small : ((4:ℝ)^tower k k)^2 * δ ≤ η) (q : Grid L) (Y : Mat L)
    (hy : Pseudo Y (guess q) (tower k k) (3*B)) (near : ∀ C, |rect (G.adj-Y) C| ≤ δ) :
    (plans G η true (tower k k)).Nonempty := by
  obtain ⟨i,hi,g,hg,h⟩ := theorem12 Y hk hy
  refine ⟨⟨⟨i,by omega⟩,q,g⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  change ∀ C, Within g C → tests (G.adj-full (guess q) (averaged G.adj (guess q) g)) C ≤ 14*η
  rw [show 14*η = 2*(7*η) by ring]
  apply smooth_tests G.adj (guess_pos q) g _ hg
  intro C hc
  have e : tests (Y-full (guess q) (output Y (guess q) i)) C ≤ 6*η :=
    le_of_mul_le_mul_right (by linarith only [h C hc,he]) (by positivity : 0 < Real.sqrt k)
  have u := triangle (G.adj-Y) (Y-full (guess q) (output Y (guess q) i)) C
  rw [sub_add_sub_cancel] at u
  exact u.trans ((add_le_add ((many hi hd near C).trans small) e).trans_eq (by ring))

end GraphRegularity.Compress
