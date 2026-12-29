import EpicFail.Incidence
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Nat.Sqrt

noncomputable section
namespace EpicFail.Incidence
open Cloud Short

theorem parameters {n d : ℕ} (hd : 0 < d) (hn : 8*d ≤ n) :
    ∃ q, Nat.Prime q ∧ 2*q^2*d ≤ n ∧ n ≤ 8*q^2*d := by
  let a := Nat.sqrt (n/(8*d))
  have pos : 0 < 8*d := by omega
  have ha : 0 < a := Nat.sqrt_pos.mpr
    ((Nat.le_div_iff_mul_le pos).mpr (by simpa using hn))
  obtain ⟨q,hq,lt,le⟩ := Nat.exists_prime_lt_and_le_two_mul a ha.ne'
  refine ⟨q,hq,?_,?_⟩
  · calc
      2*q^2*d ≤ 2*(2*a)^2*d := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left le 2))
      _ = a*a*(8*d) := by ring
      _ ≤ n := (Nat.le_div_iff_mul_le pos).mp (Nat.sqrt_le _)
  · have lt' : n/(8*d) < q*q :=
      (Nat.lt_succ_sqrt _).trans_le (Nat.mul_le_mul lt lt)
    have h := (Nat.div_lt_iff_lt_mul pos).mp lt'
    exact h.le.trans (by apply le_of_eq; ring)

/-- The size statement is on an explicit finite type with exactly n vertices.
Both graphs are simple and the emulator can use arbitrary shortcut edges. -/
def Witness (V : Type) [Fintype V] [DecidableEq V] (n f : ℕ) : Prop :=
  Fintype.card V = n ∧ ∃ E : Edges V, (∀ x, s(x,x) ∉ E) ∧
    ∀ H, (∀ x, s(x,x) ∉ H) → EFT E H unit f 3 → n^3*f ≤ 73728*H.card^2

theorem large {n f d q : ℕ} (hd : 0 < d) (hf : 4*(d-1) ≤ f) (hf' : f ≤ 4*d)
    (hq : Nat.Prime q) (hmin : 2*q^2*d ≤ n) (hmax : n ≤ 8*q^2*d) :
    letI := Fact.mk hq
    Witness (Vertex (ZMod q) d (n-2*q^2*d)) n f := by
  let _ := Fact.mk hq
  let p := n - 2*q^2*d
  refine ⟨?_,graph (ZMod q) d p,simple,?_⟩
  · rw [order,ZMod.card]; omega
  intro H sh hh
  have cap := lower simple sh thin (fiber_size hd) hd hf hh
  rw [size,ZMod.card] at cap
  calc
    n^3*f ≤ (8*q^2*d)^3*(4*d) := Nat.mul_le_mul (Nat.pow_le_pow_left hmax _) hf'
    _ = 2048*(q^3*d^2)^2 := by ring
    _ ≤ 2048*(6*H.card)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap _)
    _ = _ := by ring

theorem small {n f : ℕ} (hn : 2 ≤ n) (hf : f < n) (hs : n ≤ 8*f) :
    Witness (Fin n) n f := by
  obtain ⟨E,he,h⟩ := theorem_one_seven n f 2 hn hf
  refine ⟨Fintype.card_fin _,E,he,?_⟩
  intro H _ hh
  have cap := h H hh
  calc
    n^3*f = n*(n^2*f) := by ring
    _ ≤ 8*f*(n^2*f) := Nat.mul_le_mul_right _ hs
    _ = 8*(n*f)^2 := by ring
    _ ≤ 8*(8*H.card)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap _)
    _ = 512*H.card^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

/-- Theorem 8.2 and lower half of Theorem 1.6. No girth or divisibility premise. -/
theorem theorem_eight_two (n f : ℕ) (hn : 2 ≤ n) (hf : 1 ≤ f) (hlt : f < n) :
    ∃ (V : Type) (i : Fintype V) (j : DecidableEq V), @Witness V i j n f := by
  let d := f/4 + 1
  have hd : 0 < d := by unfold d; omega
  by_cases h : 8*d ≤ n
  · obtain ⟨q,hq,hmin,hmax⟩ := parameters hd h
    exact ⟨_,_,_,large hd (by unfold d; omega) (by unfold d; omega) hq hmin hmax⟩
  · exact ⟨_,_,_,small hn hlt (by unfold d at h; omega)⟩

end EpicFail.Incidence
