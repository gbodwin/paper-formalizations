import OnlineReachabilityPreservers.ZTwinClean

/-! Maximize over both positive integer budgets in a finite rectangle. -/
set_option autoImplicit false
noncomputable section
namespace OnlineReachabilityPreservers.Twin
open Finset
variable {n p k N P : ℕ} {half : Bool} {s : ℝ}

theorem maximum (half : Bool) (k : ℕ) (hn : 0 < N) (hp : 0 < P) :
    ∃ n ≤ N, ∃ p ≤ P, ∃ paths : Fin p → List (Fin n), ∃ s,
      Record half k paths s ∧ Bound half k N P s := by
  classical
  choose rows spec using fun i j : ℕ => localOrderExtremal_isDense (i+1) (j+1) k half
    (Nat.succ_pos _) (Nat.succ_pos _)
  let score (z : Fin N × Fin P) : ℝ :=
    ((∑ i, (rows z.1.val z.2.val i).length : ℕ):ℝ)/weight (z.1.val+1) (z.2.val+1)
  obtain ⟨⟨a,b⟩,_,best⟩ := exists_max_image univ score
    ⟨(⟨0,hn⟩,⟨0,hp⟩),mem_univ _⟩
  have ha := Nat.succ_pos a.val
  have hb := Nat.succ_pos b.val
  have w := positive ha hb
  have bound : Bound half k N P (score (a,b)) := by
    rintro (_|v) vn (_|q) qp hv hq other ss ok <;> try omega
    have z := best (⟨v,by omega⟩,⟨q,by omega⟩) (mem_univ _)
    have le := (spec v q).2.2.1 other ss ok
    exact (Nat.cast_le.mpr le).trans ((div_le_iff₀ (positive hv hq)).mp z)
  obtain ⟨ss,ok,_,d,_⟩ := spec a.val b.val
  refine ⟨_,a.isLt,_,b.isLt,rows a.val b.val,score (a,b),⟨ha,hb,ss,ok,?_,?_,?_⟩,bound⟩
  · exact div_pos (Nat.cast_pos.mpr (ha.trans_le d)) w
  · exact div_mul_cancel₀ _ w.ne'
  intro v hv q hq
  exact bound v (hv.trans a.isLt) q (hq.trans b.isLt)

theorem large {R : ℕ} {paths : Fin p → List (Fin n)} (r : Record half k paths s)
    (lower : (R:ℝ) ≤ s) : R*max n p ≤ ∑ i, (paths i).length := by
  have one (t : ℕ) (ht : 0 < t) : 1 ≤ root t := by
    exact Real.one_le_rpow (by exact_mod_cast ht) (by norm_num)
  have w : (↑(max n p):ℝ) ≤ weight n p := by
    unfold weight
    rw [Nat.cast_max]
    have a := mul_le_mul_of_nonneg_left (one n r.hn) (Nat.cast_nonneg (α:=ℝ) p)
    have b := mul_le_mul_of_nonneg_left (one p r.hp) (Nat.cast_nonneg (α:=ℝ) n)
    exact max_le (by linarith [Nat.cast_nonneg (α:=ℝ) p]) (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have z := (mul_le_mul lower w (by positivity) r.hs.le).trans_eq r.eq
  exact_mod_cast z

end OnlineReachabilityPreservers.Twin
