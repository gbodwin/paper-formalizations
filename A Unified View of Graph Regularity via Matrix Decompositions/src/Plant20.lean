import Contraction20
import Supplied18

noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Pad
variable {V : Type} [Fintype V] {b : ℕ}

omit [Fintype V] in
theorem simple_nn {A : Mat V} (h : Simple A) (p) : 0 ≤ A p := by
  rcases h.2.2 p with hp|hp <;> simp [hp]

theorem pieces {A : Mat V} (h : Simple A) :
    Simple (old A : Mat (X V 1 b)) ∧ total (old A : Mat (X V 1 b)) = total A ∧
    total (H : Mat (X V 1 b)) = 2*b := by
  have sym (x y : V) : A (y,x) = A (x,y) := h.2.1 (x,y)
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · rintro ⟨_|_,i|i|i⟩ <;> simp [old,h.1]
  · rintro ⟨⟨_|_,i|i|i⟩,⟨_|_,j|j|j⟩⟩ <;> simp [old,sym]
  · rintro ⟨⟨_|_,i|i|i⟩,⟨_|_,j|j|j⟩⟩ <;> simp [old,h.2.2]
  · have e := old_rect (a := 1) (b := b) A (fun _ => true,fun _ => true)
    simpa [total,rect,inside] using e
  · rw [H,total]
    simp only [Pi.add_apply,sum_add_distrib]
    change total (term (L,R) : Mat (X V 1 b)) + total (term (R,L) : Mat (X V 1 b)) = _
    rw [total_terms.1,total_terms.2]
    norm_num [two_mul]

theorem star_bound {d : X V 1 b → ℝ} (hd : ∀ i, 0 < d i)
    (he : ∀ i, degree H i ≤ d i) : ‖input H d‖^2 ≤ 2 := by
  by_cases h : b = 0
  · subst b
    have e : (H : Mat (X V 1 0)) = 0 := by
      funext p
      rcases p with ⟨⟨_|_,i|i|i⟩,⟨_|_,j|j|j⟩⟩ <;> simp [H,term,L,R,inside]
      · exact Fin.elim0 j
      · exact Fin.elim0 i
    rw [e,frobenius _ hd]
    simp
  have hb : 0 < (b:ℝ) := by positivity
  have l (i : Fin 1) : (b:ℝ) ≤ d (left i) := by
    apply le_trans _ (he (left i))
    simp only [degree,Fintype.sum_prod_type,Fintype.sum_bool,Fintype.sum_sum_type]
    simp [H,term,L,R,inside,left]
  have r (j : Fin b) : 1 ≤ d (right j) := by
    apply le_trans _ (he (right j))
    simp only [degree,Fintype.sum_prod_type,Fintype.sum_bool,Fintype.sum_sum_type]
    simp [H,term,L,R,inside,right]
  have lower (p : X V 1 b × X V 1 b) (e : H p = 1) : (b:ℝ) ≤ d p.1 * d p.2 := by
    rcases p with ⟨⟨_|_,i|i|i⟩,⟨_|_,j|j|j⟩⟩ <;> simp [H,term,L,R,inside] at e
    · exact (mul_one (b:ℝ)).symm.le.trans (mul_le_mul (l i) (r j) zero_le_one (hd _).le)
    · exact (one_mul (b:ℝ)).symm.le.trans (mul_le_mul (r i) (l j) hb.le (hd _).le)
  rw [frobenius _ hd]
  apply le_trans (b := ∑ p : X V 1 b × X V 1 b, H p / (b:ℝ))
  · apply sum_le_sum
    intro p _
    rcases (simpleH (V:=V) (a:=1) (b:=b)).2.2 p with e|e
    · simp [e]
    · rw [e,one_pow]
      exact one_div_le_one_div_of_le hb (lower p e)
  · rw [← sum_div]
    change total (H : Mat (X V 1 b)) / b ≤ _
    rw [(pieces (V:=V) (b:=b) (A:=0) (by simp [Simple])).2.2]
    exact (div_le_iff₀ hb).mpr le_rfl

def diagPlant (A : Mat V) (q m : ℕ) (i : X V 1 (q*m)) :=
  ((q:ℝ)+1) * degree (old A) i + degree H i + meanDegree (pad A 1 (q*m))

theorem combine {F Y : Mat V} {d : V → ℝ} {M : ℝ} (q c : ℕ)
    (hf : ∀ p, 0 ≤ F p) (hs : ∀ p, F p.swap = F p)
    (hd : ∀ i, 0 < d i) (hle : ∀ i, degree F i ≤ (1/((q:ℝ)+1)) * d i)
    (hy : ‖input Y d‖^2 ≤ 2) (md : mass d ≤ 6 * M) (hM : 0 < M) :
    Pseudo (F+Y) d ((c*(q+1))^2) (6 * (2*c+2:ℝ) * M) := by
  refine ⟨hd,?_⟩
  have proj : ‖approx (input (F+Y) d) (atom d) ((c*(q+1))^2)‖ ≤ 2*(c:ℝ)+2 := by
    apply le_of_sq_le_sq _ (by positivity)
    have U := Envelope.mixed (A:=F) (t:=1/((q:ℝ)+1)) hf hs hd (by positivity) hle ((c*(q+1))^2) Y
    refine le_trans U ?_
    push_cast
    have e : ((c:ℝ)*(q+1))^2 * (1/((q:ℝ)+1))^2 = (c:ℝ)^2 := by
      rw [← mul_pow]
      field_simp
    rw [e]
    nlinarith only [hy,Nat.cast_nonneg (α:=ℝ) c,sq_nonneg (c:ℝ)]
  exact (mul_le_mul md proj (norm_nonneg _) (by positivity)).trans_eq (by ring)

set_option maxHeartbeats 550000 in
theorem plant {A : Mat V} {m : ℕ} (h : Simple A) (hm : total A = 2*m)
    (pos : 0 < m) (q c : ℕ) :
    Pseudo (pad A 1 (q*m)) (diagPlant A q m) ((c*(q+1))^2)
      (6 * (2*c+2:ℝ) * edges q m) := by
  let I := X V 1 (q*m)
  let F : Mat I := old A
  let d := diagPlant A q m
  let G := pad A 1 (q*m)
  obtain ⟨hs,ht,hh⟩ := pieces (b:=q*m) h
  have hn : 0 < (Fintype.card I:ℝ) := by
    have : Nonempty I := ⟨left 0⟩
    exact_mod_cast Fintype.card_pos
  have hG : total G = 2 * edges q m := (supplied h hm q).2.1
  have hM : 0 < edges q m := by unfold edges; positivity
  have hu : 0 < meanDegree G := div_pos (by rw [hG]; positivity) hn
  have hl (i : I) : 0 ≤ ((q:ℝ)+1) * degree F i :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ => simple_nn hs _)
  have hr (i : I) : 0 ≤ degree H i := sum_nonneg fun _ _ => simple_nn simpleH _
  have hd (i : I) : 0 < d i := add_pos_of_nonneg_of_pos (add_nonneg (hl i) (hr i)) hu
  have he (i : I) : degree H i ≤ d i :=
    (le_add_of_nonneg_left (hl i)).trans (le_add_of_nonneg_right hu.le)
  have hle (i : I) : degree F i ≤ (1/((q:ℝ)+1)) * d i := by
    rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity),mul_comm]
    exact (le_add_of_nonneg_right (hr i)).trans (le_add_of_nonneg_right hu.le)
  have md : mass d ≤ 6 * edges q m := by
    unfold mass d diagPlant
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
    change ((q:ℝ)+1) * mass (degree F) + mass (degree (H : Mat I)) +
      (Fintype.card I:ℝ) * meanDegree G ≤ _
    rw [mass_degree,mass_degree,meanDegree,mul_div_cancel₀ _ hn.ne',hG,ht,hm,hh]
    unfold edges
    push_cast
    linarith only [Nat.cast_nonneg (α:=ℝ) m]
  exact combine q c (simple_nn hs) hs.2.1 hd hle (star_bound hd he) md hM

end GraphRegularity.Pad
