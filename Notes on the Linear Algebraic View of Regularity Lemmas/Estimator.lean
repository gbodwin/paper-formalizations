import Cells
namespace Certified
open Notes Sketch Finset
variable {n : ℕ}

def edges (E : EdgeList n) (S T : Finset (V n)) :=
  ((S ×ˢ T).filter fun p => edge E p.1 p.2).card

def predict (P : Parts (V n)) (B : Q n n) (S T : Finset (V n)) : ℚ :=
  ∑ p ∈ P ×ˢ P, coeff B p * (p.1 ∩ S).card * (p.2 ∩ T).card

theorem edges_eq (E : EdgeList n) (S T : Finset (V n)) :
    (edges E S T : ℝ) = rect (adj (graph E)) S T := by
  rw [← embed_matrix,edges,← sum_boole,sum_product]
  simp [rect,embed,matrix,apply_ite Rat.cast]

theorem predict_eq (P : Parts (V n)) (B : Q n n) (S T : Finset (V n)) :
    (predict P B S T : ℝ) = estimate P (fun p => (coeff B p : ℝ)) S T := by
  simp [predict,estimate]
  congr 1
  funext p
  congr 7 <;> exact Subsingleton.elim _ _

theorem block_estimator (E : EdgeList n) [NeZero n] {B : Q n n} {L : List (Q n n)}
    {k : ℕ} (hc : Carries k B L) {e : ℚ} (he : 0 < e)
    (hr : topCut 1 (embed (matrix E) - embed B) ≤ (e:ℝ) * F (embed (matrix E)))
    (S T : Finset (V n)) :
    |(edges E S T : ℚ) - predict (cells L) B S T| < e * (n:ℚ)^2 := by
  have ep : 0 < (e:ℝ) := by exact_mod_cast he
  rw [embed_matrix] at hr
  rw [← Rat.cast_lt (K := ℝ),Rat.cast_abs,Rat.cast_sub,Rat.cast_natCast,predict_eq,
    edges_eq,← representation (cells_partition L) (constant hc),
    ← dot_box,← dot_box,Geometry.comm,Geometry.comm _ (box S T) (embed B),
    ← Geometry.sub, Geometry.comm,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast]
  have hbox : Cut 1 (box S T) := by simpa using cut_one S T 1
  have hb : F (box S T) ≤ (n:ℝ) := by simpa [V] using box_size S T
  have ha : F (adj (graph E)) < (n:ℝ) := by simpa [V] using adj_size (graph E)
  refine lt_of_le_of_lt ((g n n).test (atomic (boxes _ _)) hbox _) ?_
  calc
    _ ≤ (e:ℝ) * F (adj (graph E)) * F (box S T) :=
      mul_le_mul_of_nonneg_right hr ((g n n).size_nn _)
    _ ≤ (e:ℝ) * F (adj (graph E)) * (n:ℝ) :=
      mul_le_mul_of_nonneg_left hb (mul_nonneg ep.le ((g n n).size_nn _))
    _ < (e:ℝ) * (n:ℝ) * n := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left ha ep) (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n))
    _ = _ := by ring

def weakGraph (E : EdgeList n) (e : ℚ) :=
  let t := traceSolve (matrix E) e (fun _ => 1)
  (cells t.2,t.1.sketch)

theorem graph7 (E : EdgeList n) [NeZero n] {e : ℚ} (he : 0 < e) :
    let out := weakGraph E e
    Partition out.1 ∧ (out.1.card:ℝ) ≤ (4:ℝ)^(1/(e:ℝ)^2 : ℝ) ∧
    OnBlocks (embed out.2) out.1 (fun p => (coeff out.2 p:ℝ)) ∧
    ∀ S T, |(edges E S T : ℚ) - predict out.1 out.2 S T| < e * (n:ℚ)^2 := by
  obtain ⟨ht,hc⟩ := trace_spec (matrix E) e (fun _ => 1)
  obtain ⟨hi,_,hr,_⟩ := solve_spec (matrix E) he (fun _ => 1)
  rw [← ht] at hi hr
  refine ⟨cells_partition _,?_,constant hc,block_estimator E hc he hr⟩
  have hs (i : ℕ) : steps (fun _ => 1) i = i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [steps,ih]
  rw [hs] at hc
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4) hi.le)
  rw [Real.rpow_natCast]
  simp only [weakGraph]
  exact_mod_cast (cells_card (traceSolve (matrix E) e (fun _ => 1)).2).trans (Nat.pow_le_pow_right (by decide : 0 < 4) hc.1)
end Certified
