import Factors20

noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Factors
open GraphRegularity.Dynamic
variable {V : Type} [Fintype V] {r : ℕ}

def pos (x : ℝ) (b : Bool) := if b then max x 0 else max (-x) 0

theorem parts (x : ℝ) :
    pos x true - pos x false = x ∧ pos x true + pos x false = |x| := by
  rcases le_total 0 x with h|h
  · simp [pos,max_eq_left h,max_eq_right (neg_nonpos.mpr h),abs_of_nonneg h]
  · simp [pos,max_eq_right h,max_eq_left (neg_nonneg.mpr h),abs_of_nonpos h]

theorem merge {D h : ℝ} (hd : 0 ≤ D) (f : V → ℝ) (S T : Finset V)
    (close : ∀ b, D * |(∑ i ∈ T, pos (f i) b) - ∑ i ∈ S, pos (f i) b| ≤
      h * ∑ i, pos (f i) b) :
    D * |(∑ i ∈ T, f i) - ∑ i ∈ S, f i| ≤ h * absMass f := by
  let a (U : Finset V) b := ∑ i ∈ U, pos (f i) b
  have e (U : Finset V) : ∑ i ∈ U, f i = a U true - a U false := by
    simp only [a,← sum_sub_distrib,(parts _).1]
  have g : absMass f = a univ true + a univ false := by
    simp only [absMass,a,← sum_add_distrib,(parts _).2]
  rw [e T,e S,g,sub_sub_sub_comm,mul_add h]
  apply (mul_le_mul_of_nonneg_left (abs_sub _ _) hd).trans
  rw [mul_add]
  exact add_le_add (close true) (close false)

theorem two {x y u v M N h B D : ℝ} (hd : 0 ≤ D) (hh : 0 ≤ h)
    (hx : |x| ≤ M) (hv : |v| ≤ N) (ht : D * |u-x| ≤ h*M)
    (hy : D * |v-y| ≤ h*N) (hb : M*N ≤ B) : D * |x*y-u*v| ≤ 2*h*B := by
  have e := mul_le_mul ht hv (abs_nonneg _) (mul_nonneg hh ((abs_nonneg _).trans hx))
  have g := mul_le_mul hy hx (abs_nonneg _) (mul_nonneg hh ((abs_nonneg _).trans hv))
  rw [abs_sub_comm u x] at e
  rw [abs_sub_comm v y] at g
  rw [show x*y-u*v = (x-u)*v+(y-v)*x by ring]
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) hd).trans
  rw [abs_mul,abs_mul]
  linarith only [e,g,mul_le_mul_of_nonneg_left hb hh]

def feature (u v : Fin r → V → ℝ) (k : (Fin r × Bool) × Bool) (i : V) :=
  pos (if k.1.2 then u k.1.1 i else v k.1.1 i) k.2

theorem formula (u v : Fin r → V → ℝ) (Y : Mat V)
    (he : ∀ p, Y p = ∑ k, u k p.1 * v k p.2) (S : Finset V) :
    Dynamic.score Y S = ∑ k, (∑ i ∈ S, u k i) * ∑ j ∈ Sᶜ, v k j := by
  calc
    _ = ∑ i ∈ S, ∑ j ∈ Sᶜ, Y (i,j) := by
      simp only [Dynamic.score,rect,Fintype.sum_prod_type]
      rw [← show univ.filter (fun x => x ∈ S) = S from by simp] 
      simp only [sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases h : i ∈ S
      · have hs : (univ.filter fun x => x ∈ S)ᶜ = univ.filter (fun x => x ∉ S) := by ext; simp
        rw [hs,sum_filter]
        simp [cutOf,inside,h]
      · simp [cutOf,inside,h]
    _ = _ := by
      simp only [he,sum_mul,mul_sum]
      rw [sum_comm (s:=S) (t:=Sᶜ),sum_comm (s:=univ) (t:=Sᶜ)]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]

theorem represent (u v : Fin r → V → ℝ) (Y : Mat V) {B : ℝ}
    (he : ∀ p, Y p = ∑ k, u k p.1 * v k p.2)
    (hb : ∀ k, absMass (u k) * absMass (v k) ≤ B)
    (t : Dynamic.Tree V) (ht : Valid t) (hu : nodes t = univ)
    (D : ℕ) (S : Finset V) :
    ∃ T ∈ dp (feature u v) D t, T.card = S.card ∧
      D * |Dynamic.score Y S - Dynamic.score Y T| ≤ r * (2 * (height t:ℝ) * B) := by
  have hg (k i) : 0 ≤ feature u v k i := by unfold feature pos; split <;> exact le_max_right _ _
  obtain ⟨T,hT,hc,e⟩ := dp_cover _ D hg t ht S
  rw [hu,inter_univ] at hc
  simp only [hu,inter_univ] at e
  have upper (f : V → ℝ) (U : Finset V) : |∑ i ∈ U, f i| ≤ absMass f :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_univ_sum_of_nonneg fun i => abs_nonneg (f i))
  refine ⟨T,hT,hc,?_⟩
  rw [formula u v Y he,formula u v Y he,← sum_sub_distrib]
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg D)).trans
  rw [mul_sum]
  apply le_trans (b:=∑ _ : Fin r, 2 * (height t:ℝ) * B)
  · apply sum_le_sum
    intro k _
    apply two (Nat.cast_nonneg _) (Nat.cast_nonneg _) (upper (u k) S) (upper (v k) Tᶜ)
      (merge (Nat.cast_nonneg _) (u k) _ _ (fun b => e ((k,true),b))) _ (hb k)
    have g := merge (h:=(height t:ℝ)) (Nat.cast_nonneg D) (v k) S T (fun b => e ((k,false),b))
    rw [show (∑ i ∈ Tᶜ, v k i) - ∑ i ∈ Sᶜ, v k i =
      (∑ i ∈ S, v k i) - ∑ i ∈ T, v k i by
        linarith only [sum_add_sum_compl T (v k),sum_add_sum_compl S (v k)],abs_sub_comm]
    exact g
  · simp

end GraphRegularity.Factors
