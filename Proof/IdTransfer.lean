import IdJob
namespace LightEFTSpanners.NativeWeighted.Layers
open Finset Raw Raw.Binary
open scoped NNReal
variable {n m q f b : ℕ} {d : Rows n m} {G : Graph (Fin n) (Fin m)} {A S : Ids m}
variable {w v : Fin m → ℝ≥0} {a t : ℝ≥0}

theorem compare_walk {u z : G.vertexSet} {F : Ids m}
    (h : ∀ e ∈ A, w e ≤ v e ∧ v e ≤ a*w e) (hs : S ⊆ A)
    (p : Walk G S F u z) : p.weight w ≤ p.weight v ∧ p.weight v ≤ a*p.weight w := by
  induction p with
  | nil => simp [Walk.weight]
  | cons e _ he _ p ih =>
    have hh := h e (hs he)
    rw [Walk.weight,Walk.weight,mul_add]
    exact ⟨add_le_add hh.1 ih.1,add_le_add hh.2 ih.2⟩

theorem transfer (h : ∀ e ∈ A, w e ≤ v e ∧ v e ≤ a*w e)
    (ht : 1 < t) (hm : Meets G v A q f t S) :
    IsEFTSpanner G w A S f (t*a) ∧
    (totalWeight w S : ℝ) ≤
      (1+2*extremalLightness n ((t+1:ℝ≥0):ℝ))*6*(a:ℝ)*(minimumPreserverWeight G w A q:ℝ) := by
  obtain ⟨hs,hl⟩ := hm
  refine ⟨⟨hs.1,?_⟩,?_⟩
  · intro F hF u z p
    obtain ⟨r,hr⟩ := hs.2 F hF u z p
    rw [mul_assoc]
    exact ⟨r,(compare_walk h hs.1 r).1.trans
      (hr.trans (mul_le_mul_of_nonneg_left (compare_walk h Subset.rfl p).2 zero_le))⟩
  · obtain ⟨B,hb,he,_⟩ := minimumPreserverWeight_attained G w A q
    obtain ⟨_,_,_,hmin⟩ := minimumPreserverWeight_attained G v A q
    have hcost : minimumPreserverWeight G v A q ≤ a*minimumPreserverWeight G w A q := by
      apply (hmin B hb).trans
      rw [← he,totalWeight,totalWeight,mul_sum]
      exact sum_le_sum fun e he => (h e (hb.1 he)).2
    have hsmall : totalWeight w S ≤ totalWeight v S :=
      sum_le_sum fun e he => (h e (hs.1 he)).1
    have hL := extremalLightness_nonneg n (show (2:ℝ) < ((t+1:ℝ≥0):ℝ) by
      exact_mod_cast (show (2:ℝ≥0) < t+1 by linarith))
    rw [mul_assoc _ (a:ℝ)]
    apply le_trans (show (totalWeight w S:ℝ) ≤ (totalWeight v S:ℝ) by exact_mod_cast hsmall)
    exact hl.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hcost) (by positivity))

/-- Finite rational record existence for every positive real multigraph.
Computation begins with the supplied encoding, without an exact-real oracle. -/
theorem represent (ha : 1 < a) (hw : ∀ e ∈ A, 0 < w e) (r : ℚ)
    (hg : ∀ e ∈ A, ∃ x y, G.IsLink e x y ∧ x ≠ y) (hn : 0 < n) :
    ∃ (d : Rows n m) (v : Fin m → ℝ≥0) (b : ℕ), Represents d G v A b ∧ Fits b r ∧
      (∀ e ∈ A, 0 < d.cost e) ∧ ∀ e ∈ A, w e ≤ v e ∧ v e ≤ a*w e := by
  classical
  have ends (e : Fin m) : ∃ x y, e ∈ A → G.IsLink e x y ∧ x ≠ y := by
    by_cases he : e ∈ A
    · obtain ⟨x,y,h⟩ := hg e he
      exact ⟨x,y,fun _ => h⟩
    · exact ⟨⟨0,hn⟩,⟨0,hn⟩,fun h => (he h).elim⟩
  choose x y hx using ends
  have approx (e : Fin m) : ∃ c : ℚ, 0 < c ∧
      (e ∈ A → (w e:ℝ) ≤ c ∧ (c:ℝ) ≤ (↑(a*w e):ℝ)) := by
    by_cases he : e ∈ A
    · have hlt : (w e:ℝ) < (↑(a*w e):ℝ) := by exact_mod_cast lt_mul_of_one_lt_left (hw e he) ha
      obtain ⟨c,hc,hc'⟩ := exists_rat_btwn hlt
      exact ⟨c,by exact_mod_cast (show (0:ℝ) < w e by exact_mod_cast hw e he).trans hc,
        fun _ => ⟨hc.le,hc'.le⟩⟩
    · exact ⟨1,by decide,fun h => (he h).elim⟩
  choose c hc using approx
  let b := 1+rationalBits r+univ.sup (fun e => rationalBits (c e))
  let v : Fin m → ℝ≥0 := fun e => ⟨c e,by exact_mod_cast (hc e).1.le⟩
  refine ⟨⟨x,y,c⟩,v,b,⟨fun e he => (hx e he).1,fun e he => (hx e he).2,fun _ _ => rfl,?_,
    by unfold b;omega⟩,rational_fit (by unfold b;omega),fun e _ => (hc e).1,?_⟩
  · intro e _
    exact rational_fit ((le_sup (f:=fun j => rationalBits (c j)) (mem_univ e)).trans
      (Nat.le_add_left _ _))
  · intro e he
    exact ⟨NNReal.coe_le_coe.mp ((hc e).2 he).1,NNReal.coe_le_coe.mp ((hc e).2 he).2⟩

end LightEFTSpanners.NativeWeighted.Layers
