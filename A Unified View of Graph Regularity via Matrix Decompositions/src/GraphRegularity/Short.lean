import GraphRegularity.Oracle
noncomputable section
open scoped Classical RealInnerProductSpace
open Finset
namespace GraphRegularity.Oracle
variable {V : Type} [Fintype V]
variable (A : Mat V) (d : V → ℝ) (τ : ℝ) (find : Mat V → Cut V)

def chosen (i : ℕ) := query A d find (walk A d τ find i)
def coeff (i : ℕ) := factor (mass d) τ (reading A d find (walk A d τ find i))

theorem term_bound (hm : 0 < mass d) (ht : 0 < τ) (i : ℕ) :
    |coeff A d τ find i| * mass d ^ 2 ≤ τ := by
  unfold coeff factor
  split
  · simp [ht.le]
  · rw [abs_div,abs_of_pos (pow_pos hm 2),div_mul_cancel₀ _ (pow_pos hm 2).ne']
    split <;> simp [abs_of_pos ht]

theorem short (hd : ∀ v, 0 < d v) (r : ℕ) (p : V × V) :
    decode d (walk A d τ find r) p =
    ∑ i : Fin r, if inside (chosen A d τ find i.val) p then coeff A d τ find i.val else 0 := by
  let z (i : ℕ) := decode d (walk A d τ find i) p
  have he (i : ℕ) : (if inside (chosen A d τ find i) p then coeff A d τ find i else 0) =
      z (i+1) - z i := by
    have hr := root_pos hd p
    change _ = (walk A d τ find (i+1)).ofLp p / root d p - _
    rw [walk]
    change _ = ((walk A d τ find i).ofLp p +
      coeff A d τ find i * (atom d (chosen A d τ find i)).ofLp p) / root d p -
        (walk A d τ find i).ofLp p / root d p
    rw [add_div,add_sub_cancel_left]
    by_cases h : inside (chosen A d τ find i) p <;> simp [atom,h,hr.ne']
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range (fun i => z (i+1)-z i),sum_range_sub]
  simp [z,decode,walk]

theorem repair10 {r : ℕ} {B K : ℝ}
    (hr : 0 < r) (h : Pseudo A d r B) (hm : 0 < mass d) (ht : 0 < τ)
    (enough : B < Real.sqrt r * τ) (hk : 0 ≤ K) (oracle : Guarantee find K) :
    let H := decode d (walk A d τ find r)
    (∀ p, H p = ∑ i : Fin r, if inside (chosen A d τ find i.val) p then
        coeff A d τ find i.val else 0) ∧
    (∀ i < r, |coeff A d τ find i| * mass d ^ 2 ≤ τ) ∧
    (∀ C, |rect (A - full d H) C| ≤ K * (2 * τ)) :=
  ⟨short A d τ find h.1 r,fun i _ => term_bound A d τ find hm ht i,
    guarantee_walk A d τ find hr h hm ht enough hk oracle⟩

theorem weak_algorithm (G : Graph V) {r : ℕ} {B K : ℝ}
    (hr : 0 < r) (h : Pseudo G.adj d r B) (hm : 0 < mass d) (ht : 0 < τ)
    (enough : B < Real.sqrt r * τ) (hk : 0 ≤ K) (oracle : Guarantee find K) :
    let f : V → Label r := fun v i =>
      ((chosen G.adj d τ find i.val).1 v,(chosen G.adj d τ find i.val).2 v)
    let H := G.coarse f h.1
    ConstantOn f H ∧ ∀ C, |rect (G.adj - H.adj) C| ≤ 4 * K * τ := by
  intro f H
  obtain ⟨he,_,hb⟩ := repair10 G.adj d τ find hr h hm ht enough hk oracle
  let Y := decode d (walk G.adj d τ find r)
  have hf (p q : V × V) (hp : f p.1 = f q.1) (hq : f p.2 = f q.2) : Y p = Y q := by
    unfold Y
    rw [he,he]
    apply sum_congr rfl
    intro i _
    let D := chosen G.adj d τ find i.val
    have hu : D.1 p.1 = D.1 q.1 := congrArg Prod.fst (congrFun hp i)
    have hv : D.2 p.2 = D.2 q.2 := congrArg Prod.snd (congrFun hq i)
    unfold D at hu hv
    rw [inside,inside,hu,hv]
  refine ⟨coarse_constant G f h.1,fun C => ?_⟩
  let E := G.adj - full d Y
  change |rect (G.adj - full d (averaged G.adj d f)) C| ≤ _
  rw [average_identity G.adj f h.1 hf,rect_sub,transfer E f h.1 C]
  obtain ⟨D,hD⟩ := round_two E (fun v => frac d f C.1 (f v)) (fun v => frac d f C.2 (f v))
    (fun v => frac_bounds f h.1 C.1 _) (fun v => frac_bounds f h.1 C.2 _)
  exact (abs_sub _ _).trans ((add_le_add (hb C) (hD.trans (hb D))).trans_eq (by ring))

end GraphRegularity.Oracle
