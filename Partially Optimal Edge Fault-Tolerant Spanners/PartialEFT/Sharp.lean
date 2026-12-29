import PartialEFT.OctagonFamily

namespace PartialEFT.Incidence
open Finset
open scoped ENNReal

variable {N f C A B : ℕ}

/-- An exact-order unit-weight instance. The size guarantee applies to every
stretch-13 spanner at the requested fault budget. -/
def Achieves (N f : ℕ) (P : ℕ → Prop) : Prop :=
  ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : LinearOrder E)
    (G : Graph V E), Fintype.card V = N ∧
      ∀ H : Finset E, G.EFT (fun _ => 1) univ H f 13 → P H.card

def sizeFactor (C : ℕ) := 4^3*(16*loss C)^8 + 6^7*(2^29+C^11+1)

/-- Cover bounded orders as well as f=1. The cost in the dense coefficient
depends only on the fixed growth constant C. -/
theorem small_order (n : 2 ≤ N) (hf : 1 ≤ f) (cap : f ≤ N)
    (growth : N ≤ (C*f)^11) (small : N < 2^29 ∨ f = 1) :
    Witness N f (sizeFactor C) := by
  have bound : N ≤ 2^29+C^11+1 := by
    rcases small with h | h
    · omega
    · rw [h,mul_one] at growth
      omega
  obtain ⟨V,E,iv,ie,io,G,s,h⟩ := linear_term n cap
  refine ⟨V,E,iv,ie,io,G,s,fun H eft => ?_⟩
  obtain ⟨eq,le⟩ := h 13 H eft
  refine ⟨eq,?_,le⟩
  calc
    f^3*N^8 = (f^3*N^7)*N := by ring
    _ ≤ (f^7*N^7)*(2^29+C^11+1) := Nat.mul_le_mul
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hf (by decide))) bound
    _ = (f*N)^7*(2^29+C^11+1) := by rw [mul_pow]
    _ ≤ (6*H.card)^7*(2^29+C^11+1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left le _)
    _ = 6^7*(2^29+C^11+1)*H.card^7 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

theorem all_orders (n : 2 ≤ N) (hf : 1 ≤ f) (growth : N ≤ (C*f)^11)
    (cap : f ≤ N) : Witness N f (sizeFactor C) := by
  by_cases small : N < 2^29 ∨ f = 1
  · exact small_order n hf cap growth small
  obtain ⟨V,E,iv,ie,io,G,s,h⟩ :=
    Suzuki.Return.exact_lower (by omega : 2^29 ≤ N) (by omega : 2 ≤ f) growth cap
  refine ⟨V,E,iv,ie,io,G,s,fun H eft => ?_⟩
  obtain ⟨eq,d,l⟩ := h H eft
  exact ⟨eq,d.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)),l⟩

/-- Both lower terms on one graph, for every budget, each capped separately
at the order of magnitude of the number of possible edges. -/
theorem saturated (n : 2 ≤ N) (hf : 1 ≤ f) (growth : N ≤ (C*f)^11) :
    Achieves N f (fun m =>
      (min f (N^2))^3*N^8 ≤ sizeFactor C*m^7 ∧ min f N*N ≤ 6*m) := by
  by_cases cap : f ≤ N
  · obtain ⟨V,E,iv,ie,io,G,s,h⟩ := all_orders n hf growth cap
    have sq : f ≤ N^2 := cap.trans (by nlinarith)
    rw [min_eq_left cap,min_eq_left sq]
    exact ⟨V,E,iv,ie,io,G,s,fun H eft => (h H eft).2⟩
  obtain ⟨V,E,iv,ie,io,G,s,h⟩ := linear_term n (le_refl N)
  refine ⟨V,E,iv,ie,io,G,s,fun H eft => ?_⟩
  have b := (h 13 H ⟨eft.1,fun F sub size => eft.2 F sub (size.trans (by omega))⟩).2
  rw [min_eq_right (by omega : N ≤ f)]
  refine ⟨?_,b⟩
  have coeff : 6^7 ≤ sizeFactor C := by
    unfold sizeFactor
    exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_add_left _ _)
  calc
    _ ≤ (N^2)^3*N^8 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (min_le_right _ _) _)
    _ = (N*N)^7 := by ring
    _ ≤ (6*H.card)^7 := Nat.pow_le_pow_left b _
    _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_right _ coeff

/-- For the converse, the full graph is itself a spanner. Simplicity
injects its edge labels into ordered endpoint pairs. -/
theorem capacity {P : ℕ → Prop} (h : Achieves N f P) : ∃ m ≤ N^2, P m := by
  obtain ⟨V,E,iv,ie,io,G,s,p⟩ := h
  have inj : Function.Injective (fun e => (G.left e,G.right e)) :=
    fun e d eq => G.simple e d (Or.inl (Prod.mk.inj eq))
  refine ⟨_,?_,p univ ⟨Subset.rfl,?_⟩⟩
  · simpa [sq,s] using Fintype.card_le_of_injective _ inj
  intro F _ _ x y
  exact le_mul_of_one_le_left' (by norm_num : (1 : ℝ≥0∞) ≤ 13)

theorem compare_min {x : ℕ} (le : f ≤ B*x) : f ≤ (B+1)*min f x := by
  by_cases e : f ≤ x
  · rw [min_eq_left e]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  rw [min_eq_right (le_of_not_ge e)]
  exact le.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))

theorem transfer {P Q : ℕ → Prop} (h : Achieves N f P) (imp : ∀ m, P m → Q m) :
    Achieves N f Q := by
  obtain ⟨V,E,iv,ie,io,G,s,p⟩ := h
  exact ⟨V,E,iv,ie,io,G,s,fun H eft => imp _ (p H eft)⟩

theorem uncapped_dense {m : ℕ} (lim : f ≤ B*N^2)
    (d : (min f (N^2))^3*N^8 ≤ sizeFactor C*m^7) :
    f^3*N^8 ≤ ((B+1)^3*sizeFactor C)*m^7 := by
  calc
    _ ≤ ((B+1)*min f (N^2))^3*N^8 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (compare_min lim) _)
    _ = (B+1)^3*((min f (N^2))^3*N^8) := by rw [mul_pow,mul_assoc]
    _ ≤ _ := by rw [mul_assoc ((B+1)^3) (sizeFactor C)]; exact Nat.mul_le_mul_left _ d

/-- Necessity of a quadratic fault cap for the first term alone. -/
theorem dense_limit (n : 2 ≤ N)
    (h : Achieves N f (fun m => f^3*N^8 ≤ A*m^7)) : f ≤ (A+1)*N^2 := by
  obtain ⟨m,small,b⟩ := capacity h
  have t : f^3*N^8 ≤ ((A+1)*N^2)^3*N^8 := calc
    _ ≤ A*m^7 := b
    _ ≤ (A+1)^3*(N^2)^7 := Nat.mul_le_mul
      (le_trans (Nat.le_succ _) (Nat.pow_le_pow_right (Nat.succ_pos A) (show 1 ≤ 3 by decide)
        |>.trans' (by simp))) (Nat.pow_le_pow_left small _)
    _ = _ := by ring
  have e := Nat.le_of_mul_le_mul_right t (pow_pos (by omega : 0 < N) 8)
  exact le_of_not_gt fun bad => e.not_gt (Nat.pow_lt_pow_left bad (by decide))

/-- Necessity of a linear fault cap for the second term. -/
theorem linear_limit (n : 2 ≤ N)
    (h : Achieves N f (fun m => f*N ≤ A*m)) : f ≤ A*N := by
  obtain ⟨m,small,b⟩ := capacity h
  apply Nat.le_of_mul_le_mul_right _ (show 0 < N by omega)
  exact b.trans ((Nat.mul_le_mul_left A small).trans (by rw [sq,mul_assoc]))

/- R may specify all admissible pairs, a prescribed budget, or a
subsequence. The constants are chosen before the pairs and their graphs. -/
variable (R : ℕ → ℕ → Prop)
  (domain : ∀ N f, R N f → 2 ≤ N ∧ 1 ≤ f ∧ N ≤ (C*f)^11)
include domain

theorem sharpB1 :
    (∃ A : ℕ, ∀ N f, R N f → Achieves N f (fun m => f^3*N^8 ≤ A*m^7)) ↔
    (∃ B : ℕ, ∀ N f, R N f → f ≤ B*N^2) := by
  constructor
  · rintro ⟨a,h⟩
    exact ⟨a+1,fun N f r => dense_limit (domain N f r).1 (h N f r)⟩
  rintro ⟨b,h⟩
  refine ⟨(b+1)^3*sizeFactor C,fun N f r => ?_⟩
  obtain ⟨n,hf,g⟩ := domain N f r
  exact transfer (saturated n hf g) (fun _ e => uncapped_dense (h N f r) e.1)

theorem sharp21 :
    (∃ A D : ℕ, ∀ N f, R N f →
      Achieves N f (fun m => f^3*N^8 ≤ A*m^7 ∧ f*N ≤ D*m)) ↔
    (∃ B : ℕ, ∀ N f, R N f → f ≤ B*N) := by
  constructor
  · rintro ⟨a,d,h⟩
    refine ⟨d,fun N f r => linear_limit (domain N f r).1 ?_⟩
    exact transfer (h N f r) (fun _ e => e.2)
  rintro ⟨b,h⟩
  refine ⟨(b+1)^3*sizeFactor C,(b+1)*6,fun N f r => ?_⟩
  obtain ⟨n,hf,g⟩ := domain N f r
  apply transfer (saturated n hf g)
  intro m e
  have lim := h N f r
  refine ⟨uncapped_dense (lim.trans (Nat.mul_le_mul_left b (by nlinarith))) e.1,?_⟩
  calc
    _ ≤ (b+1)*min f N*N := Nat.mul_le_mul_right _ (compare_min lim)
    _ ≤ _ := by rw [mul_assoc,mul_assoc (b+1) 6]; exact Nat.mul_le_mul_left _ e.2

end PartialEFT.Incidence
