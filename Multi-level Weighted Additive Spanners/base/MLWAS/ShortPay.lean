import MLWAS.ShortCut
namespace MLWAS.Continuous.Cube
open Finset
noncomputable section
open scoped Classical
open Repair (hits bits imageOf avoids smallSets small_count small_mem pow_bits avoid_card
  hits_le in_avoid repeat_bound union_bound hubBits sample_size sample_sub Weights)
variable {V : Type} {G : Continuous.Graph V} {H F K : Edges V} {x y z : V}
  {S : Finset V} {d t i j : ℝ} {a b k c N : ℕ} {D : Trip G}

variable [Fintype V] {p : ℝ}
omit [Fintype V] in
theorem live_at (pre : Walk G G.E D.x x i) (suf : Walk G G.E x D.y d)
    (bd : i+d ≤ limit D) : Live D x i :=
  ⟨by linarith [nonneg Subset.rfl suf],⟨_,le_rfl,pre⟩,⟨_,by linarith,suf.rev⟩⟩

theorem step_fee (hk : 0 < k) (m : s(x,y) ∈ G.E) (l : Live D x i) :
    1 ≤ (k:ℝ) * charge k H D s(x,y) := by
  have a : s(x,y) ∈ wide D := mem_filter.mpr ⟨m,x,by simp,i,l⟩
  unfold charge
  rw [ite_eq_left a,mul_add,mul_one_div,div_self (by positivity : (k:ℝ) ≠ 0)]
  split <;> simp

theorem back (hk : 0 < k) (sub : K ⊆ G.E) (r : Paid G K (charge k H D) x D.y d p)
    (pre : Walk G G.E D.x x i) (bd : i+d ≤ limit D) :
    (right ∅ D x i:ℝ) ≤ k*p := by
  generalize eq : D.y = dest at r
  induction r generalizing i with
  | zero => subst_vars; simp [right,need_self]
  | @more x y z d p e r ih =>
    subst z
    have m := sub e
    have q := (paid_walk r).mono sub
    have a := live_at pre (.cons m q) bd
    have b := live_at (pre.append (.edge m)) q (by linarith)
    have u := (step_need (H := ∅) (j := limit D-i) b.right
      (show s(y,x) ∈ G.E by rwa [Sym2.eq_swap]) (by rw [Sym2.eq_swap]; linarith)).1
    have v : (right ∅ D x i:ℝ) ≤ right ∅ D y (i+G.w s(x,y)) + (1:ℝ) := by
      unfold right; exact_mod_cast u
    have f := step_fee (H := H) hk m a
    have w := ih (pre.append (.edge m)) (by linarith) rfl
    rw [mul_add]
    linarith

theorem member (hk : 0 < k) (sub : K ⊆ G.E) (r : Paid G K (charge k H D) x D.y d p)
    (pre : Walk G G.E D.x x i) (bd : i+d ≤ limit D)
    (u : (left ∅ D x i:ℝ) + k*p < k) : x ∈ short D k := by
  have b := back hk sub r pre bd
  refine mem_filter.mpr ⟨mem_univ _,i,live_at pre ((paid_walk r).mono sub) bd,?_⟩
  have q : left ∅ D x i + right ∅ D x i < k := by
    exact_mod_cast (show (left ∅ D x i:ℝ) + right ∅ D x i < k by linarith)
  unfold total; omega

theorem nonneg_paid (r : Paid G K (charge k H D) x y d p) : 0 ≤ p := by
  induction r with
  | zero => exact le_rfl
  | more e _ ih => exact add_nonneg (positive_fee ..) ih

theorem follow (hk : 0 < k) (sub : K ⊆ G.E) (r : Paid G K (charge k H D) x D.y d p)
    (pre : Walk G G.E D.x x i) (bd : i+d ≤ limit D)
    (u : (left ∅ D x i:ℝ) + k*p < k)
    (w : Within G (cert G H (short D k) D.x) D.x x i) : Within G H D.x D.y (limit D) := by
  generalize eq : D.y = dest at r
  induction r generalizing i with
  | zero =>
    subst_vars
    obtain ⟨l,a,q⟩ := w
    exact ⟨_,by linarith,q.mono (cert_sub ..)⟩
  | @more x y z d p e r ih =>
    subst z
    have m := sub e
    have q := (paid_walk r).mono sub
    have a := live_at pre (.cons m q) bd
    have px := member hk sub (.more e r) pre bd u
    have pr := pre.append (.edge m)
    have f := step_fee (H := H) hk m a
    have h := (step_need (H := ∅) a.left m le_rfl).1
    have s : (left ∅ D y (i+G.w s(x,y)):ℝ) ≤ left ∅ D x i + (1:ℝ) := by
      unfold left; exact_mod_cast h
    have less : (left ∅ D y (i+G.w s(x,y)):ℝ) + k*p < k := by linarith
    have py := member hk sub r pr (by linarith) less
    refine ih pr (by linarith) less ?_ rfl
    obtain ⟨l,b,c⟩ := w
    by_contra miss
    have inside' : inside (short D k) s(x,y) := by
      intro v hv
      simp at hv
      rcases hv with rfl|rfl <;> assumption
    have bad : s(x,y) ∈ block H D k := by
      refine mem_filter.mpr ⟨m,inside',x,y,rfl,l,c,?_⟩
      rintro ⟨_,le,q⟩
      exact miss ⟨_,le.trans (add_le_add b le_rfl),q⟩
    have high : 1 ≤ charge k H D s(x,y) := by
      unfold charge; rw [ite_eq_left bad]; split <;> simp
    have fl := mul_le_mul_of_nonneg_left (high.trans (le_add_of_nonneg_right
      (nonneg_paid r))) (Nat.cast_nonneg (α := ℝ) k)
    linarith [Nat.cast_nonneg (α := ℝ) (left ∅ D x i)]

theorem charged (hk : 0 < k) (sub : K ⊆ G.E) (r : Paid G K (charge k H D) D.x D.y d p)
    (bd : d ≤ limit D) (bad : Miss H D) : 1 ≤ p := by
  by_contra! h
  apply bad
  refine follow hk sub r (.nil _) (by simpa) ?_ ⟨_,le_rfl,.nil _⟩
  simpa [left,need_self] using mul_lt_mul_of_pos_left h (by positivity : (0:ℝ)<k)

end
end MLWAS.Continuous.Cube

