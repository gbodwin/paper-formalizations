import Universal.Exact

namespace PolynomialVFT.Universal
open PolynomialVFT.Interval

/-- Use D−1 for the elementary interval branch. -/
def fastDegree (q D : ℕ) := if D ≤ 7 then D-1 else degree q D

/-- The finite test for taking a nontrivial polynomial family. -/
def fast (q D : ℕ) : Bool :=
  decide (2^71 < q) && (decide (D ≤ 7) || fits q D)

variable {q D : ℕ} {V : Type} [Fintype V]

theorem fast_spec (rank : V ≃ Fin (Fintype.card V))
    (hn : q < Fintype.card V) (hD : D = Nat.clog q (Fintype.card V))
    (hf : fast q D = true) :
    let p := (probe (2*q)).1
    let d := fastDegree q D
    p.Prime ∧ p < 2*q ∧ 1 ≤ d ∧ d ≤ D ∧ 2*q*d ≤ D*p ∧ Generated rank q p d := by
  simp only [fast,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at hf
  obtain ⟨hq,hh⟩ := hf
  let p := (probe (2*q)).1
  let d := fastDegree q D
  have hu : p < 2*q := (choose_prime hq.le).2.2.1
  have ha : 1 ≤ d ∧ Fintype.card V ≤ p^d*(p/2) ∧ 2*q*d ≤ D*p := by
    by_cases h : D ≤ 7
    · obtain ⟨hd,hv,hl⟩ := standard_volume hq hn hD (p:=p) rfl
      have he : 7*(D-1) ≤ 6*D := by omega
      rw [show d = D-1 by simp [d,fastDegree,h]]
      exact ⟨hd,hv,by nlinarith only [Nat.mul_le_mul_left q he,Nat.mul_le_mul_right D hl.le]⟩
    · rw [show d = degree q D by simp [d,fastDegree,h]]
      have ht : 1 ≤ degree q D ∧ q^D ≤ p^degree q D*(p/2) :=
        of_decide_eq_true (hh.resolve_left h)
      exact ⟨ht.1,(Nat.le_pow_clog (by omega : 1 < q) _).trans (by rw [← hD];exact ht.2),
        Nat.mul_div_le _ _⟩
  have hle : d ≤ D := Nat.le_of_mul_le_mul_left
    (ha.2.2.trans (by rw [mul_comm]; exact Nat.mul_le_mul_right D hu.le)) (by omega : 0 < 2*q)
  exact ⟨(choose_prime hq.le).1,hu,ha.1,hle,ha.2.2,generated rank hq.le hn ha.1 rfl ha.2.1⟩

/-- On the middle branch the full input, not only q, is absolutely bounded. -/
theorem finite_fallback :
    ∃ K : ℕ, ∀ q n D : ℕ, 2 ≤ q → D = Nat.clog q n → D < q →
      fast q D = false → n ≤ K := by
  obtain ⟨N,hN⟩ := short_interval estimate
  let M := N+2^71
  refine ⟨M^M,fun q n D hq hD hd hf => ?_⟩
  have hu : q ≤ M := by
    by_contra! h
    unfold M at h
    have ht : fast q D = true := by
      simp only [fast,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true]
      refine ⟨by omega,?_⟩
      by_cases ha : D ≤ 7
      · exact Or.inl ha
      · exact Or.inr (fits_of_gap (by omega) (by omega) (hN (2*q) (by omega)))
    simp [ht] at hf
  have hv : n ≤ q^D := by rw [hD];exact Nat.le_pow_clog hq n
  exact hv.trans ((Nat.pow_le_pow_left hu _).trans (Nat.pow_le_pow_right (by omega) (by omega)))

/-- For every sufficiently large universe, uniformly over prescribed q, the
singleton or the computed prime suffices. -/
theorem tail :
    ∃ K : ℕ, ∀ (W : Type) [Fintype W] (rank : W ≃ Fin (Fintype.card W)),
      K < Fintype.card W → ∀ q : ℕ, 2 ≤ q → q ≤ Fintype.card W →
        Range52.Supply rank q (Nat.clog q (Fintype.card W)) (2*q) := by
  obtain ⟨K,hK⟩ := finite_fallback
  refine ⟨K,fun W _ rank hk q hq hn => ?_⟩
  let D := Nat.clog q (Fintype.card W)
  have : NeZero q := ⟨by omega⟩
  by_cases h : Fintype.card W ≤ q ∨ q ≤ D
  · obtain ⟨I,t,H,hp,hs,hi,hc,hb,he⟩ := Range52.simple_case rank hn h
    exact ⟨I,t,H,hp,hs.trans (by omega),hi,hc,hb,he⟩
  have hf : fast q D = true := Bool.eq_true_of_not_eq_false
    (fun he => hk.not_ge (hK q _ D hq rfl (by omega) he))
  obtain ⟨hp,hu,_,hl,he,H,hi,hc,hb,hr⟩ := fast_spec rank (by omega : q < Fintype.card W) rfl hf
  let p := (probe (2*q)).1
  let d := fastDegree q D
  have hl' : d ≤ depth W := hl.trans (Range52.depth_bound hq)
  refine ⟨Fin p,_,H,by rw [Fintype.card_fin]; exact hp.pos,by rw [Fintype.card_fin]; exact hu.le,
    hi,?_,hb,fun i => Or.inr ⟨p,i.val,d,hu,i.isLt,hl',hr i⟩⟩
  intro x y hxy
  rw [Fintype.card_fin]
  exact (Nat.mul_le_mul_left q (hc x y hxy)).trans (by nlinarith only [he])

end PolynomialVFT.Universal
