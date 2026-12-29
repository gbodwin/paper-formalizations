import Amplification.Main
open SimpleGraph Finset
namespace Amplification
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V]

omit [Fintype V] in
lemma square (S : Finset V) : terminals (S ×ˢ S) = S := by
  ext x
  constructor
  · intro h
    rcases mem_union.mp h with h|h
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      exact (mem_product.mp hp).1
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      exact (mem_product.mp hp).2
  · intro h
    exact mem_union_left _ (mem_image.mpr ⟨(x,x),mem_product.mpr ⟨h,h⟩,rfl⟩)

omit [Fintype V] in
lemma to_subset (G H : SimpleGraph V) (P : Finset (V × V)) (b : ℕ)
    (h : Spans G H (terminals P ×ˢ terminals P) b) : Spans G H P b :=
  ⟨h.1, fun p hp => h.2 p (mem_product.mpr
    ⟨mem_union_left _ (mem_image_of_mem _ hp),mem_union_right _ (mem_image_of_mem _ hp)⟩)⟩

def overhead (k : ℕ) := 10*(k+k*k)*10^k

/-- Rational exponent transfer, without interpolation or logarithms.
A/d and B/d are the original exponents. C/d = B/d + (k-1)(1-A/d). -/
lemma exponents {n t m N Q H A B C d k q K L : ℕ}
    (eq : A*(k-1)+C = B+(k-1)*d)
    (orig : n^A*t^B ≤ L*m^d)
    (hn : N ≤ overhead k * (n*t^(k-1)))
    (hq : Q ≤ K*t^q)
    (hh : m*t^(k-1) ≤ 2*32^k*H) :
    N^(A*q)*Q^C ≤ K^C * (overhead k ^ A * L * (2*32^k)^d)^q * H^(d*q) := by
  have scale : (n*t^(k-1))^A*t^C ≤ L*(m*t^(k-1))^d := by
    calc
      _ = n^A*t^(A*(k-1)+C) := by rw [mul_pow,← pow_mul,mul_comm (k-1),pow_add,mul_assoc]
      _ = (n^A*t^B)*(t^(k-1))^d := by rw [eq,pow_add,pow_mul,mul_assoc]
      _ ≤ L*m^d*(t^(k-1))^d := Nat.mul_le_mul_right _ orig
      _ = _ := by rw [mul_pow,mul_assoc]
  have base : N^A*t^C ≤ overhead k ^ A * L * (2*32^k)^d * H^d := by
    calc
      _ ≤ (overhead k*(n*t^(k-1)))^A * t^C := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn _)
      _ = overhead k^A*((n*t^(k-1))^A*t^C) := by rw [mul_pow,mul_assoc]
      _ ≤ overhead k^A*(L*(2*32^k*H)^d) :=
        Nat.mul_le_mul_left _ (scale.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh d)))
      _ = _ := by rw [mul_pow (2*32^k) H]; ring
  calc
    _ ≤ N^(A*q)*(K*t^q)^C := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq _)
    _ = K^C * (N^A*t^C)^q := by
      rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,mul_comm q C]; ring
    _ ≤ K^C * (overhead k ^ A * L * (2*32^k)^d * H^d)^q :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left base _)
    _ = _ := by rw [mul_pow,← pow_mul,mul_assoc (K^C)]

/-- Both corollaries on the very same output. The assumed subset estimate
is explicit and is used only to deduce the two numerical consequences. -/
theorem corollaries (G : SimpleGraph V) (S : Finset V) {k : ℕ} (hk : 0 < k)
    (A B C d L : ℕ) (eq : A*(k-1)+C = B+(k-1)*d)
    (input : ∀ M, Spans G M (S ×ˢ S) 0 →
      Fintype.card V ^ A * S.card^B ≤ L*M.edgeFinset.card^d) :
    ∃ (W : Type) (_inst : Fintype W) (F : SimpleGraph W) (P : Finset (W × W)),
      (∃ m, Conclusion (Fintype.card V) (S.card^2) S.card m k F P) ∧
      P.card^k ≤ 7^k * (Fintype.card W)^(k+1) ∧
      (∀ H, Spans F H P (2*k-1) →
        Fintype.card W^(A*(k+1))*P.card^C ≤
          7^C * (overhead k ^ A * L * (2*32^k)^d)^(k+1) * H.edgeFinset.card^(d*(k+1))) ∧
      (∀ H, Spans F H (terminals P ×ˢ terminals P) (2*k-1) →
        Fintype.card W^(A*k)*(terminals P).card^C ≤
          (2*10^k)^C * (overhead k ^ A * L * (2*32^k)^d)^k * H.edgeFinset.card^(d*k)) := by
  obtain ⟨M,hm,_,out⟩ := amplification G (S ×ˢ S) hk
  rw [square,card_product,← sq] at out
  obtain ⟨W,inst,F,P,h⟩ := out
  have hp : P.card ≤ 7*S.card^(k+1) := by
    rw [show k+1 = 2+(k-1) by omega,pow_add]
    exact h.pairs'
  refine ⟨W,inst,F,P,⟨_,h⟩,?_,?_,?_⟩
  · have hs : S.card^k ≤ Fintype.card W := by
      rw [power hk S.card]
      exact (Nat.mul_le_mul_right _ (card_le_univ _)).trans h.vertices
    apply (Nat.pow_le_pow_left hp k).trans
    rw [mul_pow,← pow_mul,mul_comm (k+1) k,pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)
  · intro H hh
    exact exponents eq (input M hm) h.vertices' hp (h.hard H hh)
  · intro H hh
    exact exponents eq (input M hm) h.vertices' h.endpoints'
      (h.hard H (to_subset F H P _ hh))
end
end Amplification
