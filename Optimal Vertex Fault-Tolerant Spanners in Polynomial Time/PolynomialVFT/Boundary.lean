import PolynomialVFT.VariableWork

namespace PolynomialVFT.Conditional
variable {q n a c : ℕ}

/-- The input determines the ceiling and all saved descriptors. -/
def packets (q n c : ℕ) :=
  save (train q n (Nat.clog q n-1) (bits q n) (c*q))

theorem twelve_packets (q n : ℕ) : packets q n 12 = make q n (Nat.clog q n) := rfl

def Guarantee (q n c : ℕ) :=
  0 < q ∧ 0 < c ∧
  Delivered q n (c*q) (bits q n) (c*Nat.clog q n+1) (packets q n c) ∧
  Charged q n (Nat.clog q n) (c*q)

/-- The cardinality and collision bound apply directly to the evaluations
of the saved descriptors. This is the cross-multiplied uniform guarantee. -/
theorem packet_probability (h : Guarantee q n c) :
    let P := packets q n c
    0 < P.length ∧ ∀ x y : Fin n, x ≠ y →
      q*count (fun i : Fin P.length =>
        (lookup q P[i] x.val).1 = (lookup q P[i] y.val).1) ≤ Nat.clog q n*P.length := by
  obtain ⟨hq,hc,⟨hl,hh⟩,_⟩ := h
  refine ⟨by rw [hl]; positivity,?_⟩
  intro x y hxy
  have aux (k : ℕ) (hk : (packets q n c).length = k)
      (hp : count (fun i : Fin k =>
        (lookup q ((packets q n c)[i.val]'(hk.symm ▸ i.isLt)) x.val).1 =
        (lookup q ((packets q n c)[i.val]'(hk.symm ▸ i.isLt)) y.val).1) < c*Nat.clog q n+1) :
      count (fun i : Fin (packets q n c).length =>
        (lookup q (packets q n c)[i] x.val).1 =
        (lookup q (packets q n c)[i] y.val).1) ≤ c*Nat.clog q n := by
    subst k
    exact Nat.le_of_lt_succ hp
  apply (Nat.mul_le_mul_left q (aux _ hl ((hh hl).2.2.1 x y hxy))).trans
  rw [hl]
  exact le_of_eq (by ring)

theorem uniform (hq : 2 ≤ q) (hn : q ≤ n) (ha : 0 < a)
    (hk : 4*a*q ≤ (q/2)^2) (hd : 2 ≤ Nat.clog q n)
    (h : let D := Nat.clog q n
         (55^(D-1))^a*n^2 ≤ D^(4*a*D)) :
    Guarantee q n (4*a) :=
  ⟨by omega,by omega,delivery hq hn (capacity_bits (by omega) n) hk (by omega)
    (quartet_capacity (by omega) hd h),charged hq hn hk⟩

theorem fixed_power (ha : 0 < a) (hq : 16*a+2 ≤ q) (hn : q ≤ n)
    (hd : 5 ≤ Nat.clog q n) (hs : q ≤ (Nat.clog q n)^a) :
    Guarantee q n (4*a) :=
  uniform (by omega) hn ha (space (by omega)) (by omega)
    (scalable hd hs (Nat.le_pow_clog (by omega) _))

theorem twelve (hq : q = 48 ∨ 50 ≤ q) (hn : q ≤ n)
    (hs : (5 ≤ Nat.clog q n ∧ q ≤ (Nat.clog q n)^3) ∨
          (2 ≤ Nat.clog q n ∧ 55^3*q^2 ≤ (Nat.clog q n)^12)) :
    Guarantee q n 12 := by
  have hk : 4*3*q ≤ (q/2)^2 := by
    rcases hq with rfl|hq
    · decide
    · exact space (by omega)
  apply uniform (by omega) hn (a := 3) (by decide) hk (by omega)
  have hv := Nat.le_pow_clog (by omega : 1 < q) n
  rcases hs with ⟨hd,hs⟩|⟨_,hs⟩
  · exact scalable hd hs hv
  · exact threshold hs hv

theorem diagonal (hq : 2 ≤ q) (hc : 0 < c) (hk : c*q ≤ (q/2)^2) :
    Guarantee q q c := by
  have he : active q q = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro z hz
    obtain ⟨hx,hy,_⟩ := (fresh_spec q).1 z hz
    simp [Nat.div_eq_of_lt hx,Nat.div_eq_of_lt hy]
  refine ⟨by omega,hc,delivery hq le_rfl (capacity_bits (by omega) q) hk (by omega) ?_,
    charged hq le_rfl hk⟩
  unfold passes
  rw [he,total,mul_zero]
  positivity

theorem logarithmic (hq : 290 ≤ q) (hn : q ≤ n) :
    Guarantee q n (8*Nat.clog 2 q) := by
  have ha := Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < q)
  rw [show 8*Nat.clog 2 q = 4*(2*Nat.clog 2 q) by ring]
  rcases hn.eq_or_lt with rfl|hh
  · exact diagonal (by omega) (by omega) (log_space hq)
  have hd : 1 < Nat.clog q n := by
    rw [Nat.lt_clog_iff_pow_lt (by omega),pow_one]
    exact hh
  exact uniform (by omega) hn (by omega) (log_space hq) hd
    (logarithmic_scale hd (Nat.le_pow_clog (by omega) _))

end PolynomialVFT.Conditional
