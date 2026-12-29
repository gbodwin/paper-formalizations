import EpicFail.GirthSix
noncomputable section
namespace EpicFail.Wenger

theorem prime_scale (n : ℕ) (hn : 16 ≤ n) :
    ∃ q, Nat.Prime q ∧ 2*q^3 ≤ n ∧ n ≤ 16*q^3 := by
  have ex : ∃ b : ℕ, n < 16*b^3 := by
    have le := Nat.le_self_pow (by decide : 3 ≠ 0) (n+1)
    exact ⟨n+1,by omega⟩
  let b := Nat.find ex
  have up : n < 16*b^3 := Nat.find_spec ex
  have big : 1 < b := by
    by_contra! no
    have le := Nat.pow_le_pow_left no 3
    omega
  have low : 16*(b-1)^3 ≤ n := le_of_not_gt (Nat.find_min ex (show b-1 < b by omega))
  obtain ⟨q,prime,lt,le⟩ := Nat.exists_prime_lt_and_le_two_mul (b-1) (by omega)
  refine ⟨q,prime,?_,up.le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))⟩
  exact (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left le 3)).trans
    (le_trans (by apply le_of_eq; ring) low)

theorem witness (n : ℕ) (hn : 16 ≤ n) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V), Fintype.card V = n ∧
      ∃ E : Edges V, (∀ x, s(x,x) ∉ E) ∧ Baseline.HighGirth E 3 ∧
        n^4 ≤ 16^4*E.card^3 := by
  obtain ⟨q,hq,lo,hi⟩ := prime_scale n hn
  let _ : Fact q.Prime := ⟨hq⟩
  let p := n-2*q^3
  refine ⟨Vertex (ZMod q) p,inferInstance,inferInstance,?_,
    graph (ZMod q) p,simple,girth,?_⟩
  · rw [order,ZMod.card]; unfold p; omega
  · rw [size,ZMod.card]
    exact (Nat.pow_le_pow_left hi 4).trans (by apply le_of_eq; ring)

/-- The unconditional baseline for the discussion after Corollary 1.3.
All shortcuts are permitted and the final comparison uses ordinary walks. -/
theorem baseline (n f : ℕ) (hn : 16 ≤ n) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V), Fintype.card V = n ∧
      ∃ E : Edges V, ∃ hs : ∀ x, s(x,x) ∉ E,
        ∀ H, ∀ ht : ∀ x, s(x,x) ∉ H, Review.WalkEFT E H hs ht Short.unit f 5 →
          (n : ℝ)^(4/3 : ℝ) ≤ 240*H.card := by
  obtain ⟨V,i,j,sz,E,hs,g,cap⟩ := witness n hn
  refine ⟨V,i,j,sz,E,hs,?_⟩
  intro H ht h
  have hh := (Review.walk_iff hs ht).mp h ∅ (Finset.empty_subset _) (by simp)
  rw [Finset.sdiff_empty] at hh
  have le : E.card ≤ H.card * 5 := Baseline.lower hs g (by decide) hh
  have bound : n^4 ≤ 240^3*H.card^3 := by
    refine cap.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 3)).trans ?_)
    rw [mul_pow,mul_comm (H.card^3),← mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide)
  apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
  rw [mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg n),
    show (4/3 : ℝ)*↑(3 : ℕ) = ↑(4 : ℕ) by norm_num,Real.rpow_natCast]
  exact_mod_cast bound

end EpicFail.Wenger
