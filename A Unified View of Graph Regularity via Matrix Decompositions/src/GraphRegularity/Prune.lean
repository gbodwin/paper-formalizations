import GraphRegularity.Noise
noncomputable section
open Finset
open scoped Classical
namespace GraphRegularity.Cube
variable {k : ℕ}

def Close (A B : Mat (V k)) (e : ℝ) := ∀ C, |rect (A-B) C| ≤ e
def Bounded (B : Mat (V k)) (u : ℝ) :=
  (∀ p, 0 ≤ B p) ∧ (∀ p, B p.swap = B p) ∧ (∀ i, degree B i ≤ u)

theorem swap_total (A : Mat (V k)) : (∑ p, A (Prod.swap p)) = total A :=
  Equiv.sum_comp (Equiv.prodComm _ _) A

theorem trim (G : Graph (V k)) {t e : ℝ} (hc : Close (noise k t) G.adj e) :
    ∃ d : V k → ℝ, Bounded (full d G.edge) (2*N k) ∧ Close (noise k t) (full d G.edge) (5*e) := by
  let A := noise k t
  let B := G.adj
  let high (i : V k) := 2*N k < degree B i
  let d (i : V k) := if high i then 0 else G.node i
  let Y := full d G.edge
  let D : Mat (V k) := fun p => if high p.1 then B p else 0
  have hD : total D ≤ 2*e := by
    let C : Cut (V k) := (fun i => decide (high i),fun _ => true)
    have hh : rect (A-B) C = ∑ i, if high i then N k - degree B i else 0 := by
      rw [rect,Fintype.sum_prod_type]
      apply sum_congr rfl
      intro i _
      by_cases hi : high i
      · simp [C,inside,hi,sum_sub_distrib,A,noise_deg,degree]
      · simp [C,inside,hi]
    have h : total D ≤ -2 * rect (A-B) C := by
      rw [hh,total,Fintype.sum_prod_type,mul_sum]
      apply sum_le_sum
      intro i _
      by_cases hi : high i
      · simp only [D,hi,ite_true]
        change degree B i ≤ _
        unfold high at hi
        linarith
      · simp [D,hi]
    have hz : -e ≤ rect (A-B) C := (abs_le.mp (hc C)).1
    linarith only [h,hz]
  have eq (p : V k × V k) : Y p = if high p.1 ∨ high p.2 then 0 else B p := by
    by_cases hi : high p.1 <;> by_cases hj : high p.2 <;>
      simp [Y,full,d,hi,hj,B,Graph.adj]
  have hn (p) : 0 ≤ B p := G.adj_nonneg p
  have hs (p) : B (Prod.swap p) = B p := G.adj_symm p
  have hle (p) : Y p ≤ B p := by rw [eq]; split; exact hn _; exact le_rfl
  have hbd : Bounded Y (2*N k) := by
    refine ⟨fun p => ?_,fun p => ?_,fun i => ?_⟩
    · rw [eq]; split; exact le_rfl; exact hn _
    · simp only [eq,Prod.fst_swap,Prod.snd_swap,hs,or_comm]
    · by_cases hi : high i
      · simp [degree,eq,hi,(npos k).le]
      exact (sum_le_sum (s := univ) (fun j _ => hle (i,j))).trans (le_of_not_gt hi)
  have loss : total (B - Y) ≤ 4*e := by
    have h (p) : (B - Y) p ≤ D p + D p.swap := by
      by_cases hi : high p.1 <;> by_cases hj : high p.2 <;>
        simp [D,hi,hj,hs,eq,hn]
    apply (sum_le_sum (s := univ) (fun p _ => h p)).trans
    rw [sum_add_distrib,swap_total]
    change total D + total D ≤ _
    linarith
  refine ⟨d,hbd,fun C => ?_⟩
  have hr : |rect (B-Y) C| ≤ total (B-Y) := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro p _
    have hp : 0 ≤ (B-Y) p := sub_nonneg.mpr (hle p)
    split
    · exact (abs_of_nonneg hp).le
    · simpa using hp
  have ht : rect (A-Y) C = rect (A-B) C + rect (B-Y) C := by
    simp only [rect_sub]; ring
  change |rect (A-Y) C| ≤ _
  rw [ht]
  exact (abs_add_le _ _).trans ((add_le_add (hc C) (hr.trans loss)).trans_eq (by ring))

def bil (A : Mat (V k)) (f g : V k → ℝ) := ∑ p, A p * f p.1 * g p.2
def form (A : Mat (V k)) (f : V k → ℝ) := bil A f f

theorem transfer {A B : Mat (V k)} {e h : ℝ} (hc : Close A B e)
    (f : V k → ℝ) (hh : 0 < h) (hf : ∀ i, |f i| ≤ h) :
    |form A f - form B f| ≤ 4*e*h^2 := by
  let a i := max (f i) 0 / h
  let b i := max (-f i) 0 / h
  have ha (i) : 0 ≤ a i ∧ a i ≤ 1 := by
    unfold a
    exact ⟨div_nonneg (le_max_right _ _) hh.le,(div_le_one hh).mpr
      (max_le (abs_le.mp (hf i)).2 hh.le)⟩
  have hb (i) : 0 ≤ b i ∧ b i ≤ 1 := by
    unfold b
    exact ⟨div_nonneg (le_max_right _ _) hh.le,(div_le_one hh).mpr
      (max_le (by linarith [(abs_le.mp (hf i)).1]) hh.le)⟩
  have eq (i) : f i = (a i - b i)*h := by
    unfold a b
    rw [← sub_div,div_mul_cancel₀ _ hh.ne']
    rcases le_total (f i) 0 with u|u
    · rw [max_eq_right u,max_eq_left (neg_nonneg.mpr u)]; ring
    · rw [max_eq_left u,max_eq_right (neg_nonpos.mpr u)]; ring
  let R := A-B
  have H (x y : V k → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
      (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) : |bil R x y| ≤ e := by
    obtain ⟨C,hC⟩ := round_two R x y hx hy
    exact hC.trans (hc C)
  have hr : |bil R a a - bil R a b - bil R b a + bil R b b| ≤ 4*e := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp (H a a ha ha),abs_le.mp (H a b ha hb),
      abs_le.mp (H b a hb ha),abs_le.mp (H b b hb hb)]
  have hv : form A f - form B f =
      (bil R a a - bil R a b - bil R b a + bil R b b)*h^2 := by
    simp only [form,bil,← sum_sub_distrib,← sum_add_distrib,sum_mul]
    apply sum_congr rfl
    intro p _
    rw [eq p.1,eq p.2]
    simp only [R,Pi.sub_apply]
    ring
  rw [hv,abs_mul,abs_of_nonneg (sq_nonneg h)]
  exact mul_le_mul_of_nonneg_right hr (sq_nonneg _)

end GraphRegularity.Cube
