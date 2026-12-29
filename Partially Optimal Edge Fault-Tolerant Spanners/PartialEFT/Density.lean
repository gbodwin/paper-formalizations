import PartialEFT.Full
import PartialEFT.Algorithms

namespace PartialEFT.Graph
open Finset
variable {V E : Type} [LinearOrder E] {G : Graph V E} {H : Finset E}
  {B : Finset (E × E)} {k f r n m q : ℕ}

/-- Only incidence as the lighter member needs to be bounded. -/
theorem prune (strong : G.Strong H B r) (hf : 0 < f) (budget : B.card ≤ H.card*f) :
    ∃ D C, H.card ≤ 2*D.card ∧ G.Strong D C r ∧ C.card ≤ D.card*(2*f) ∧ Local D C (2*f) := by
  let A := H.filter (fun e => 2*f < (fathers B e).card)
  let D := H \ A
  let C := B.filter (fun z => z.1 ∈ D ∧ z.2 ∈ D)
  have mass : A.card * (2*f) ≤ B.card := by
    calc
      _ = ∑ _x ∈ A, 2*f := by simp
      _ ≤ ∑ x ∈ A, (B.filter (fun z => z.2 = x)).card :=
        sum_le_sum fun x hx => (mem_filter.mp hx).2.le.trans card_image_le
      _ ≤ B.card := by
        rw [sum_card_fiberwise_eq_card_filter B A Prod.snd]
        exact card_filter_le _ _
  have half : 2*A.card ≤ H.card :=
    Nat.le_of_mul_le_mul_right (by rw [mul_comm 2, mul_assoc]; exact mass.trans budget) hf
  have size : H.card ≤ 2*D.card := by
    have := card_le_card_sdiff_add_card (s := H) (t := A)
    unfold D
    omega
  refine ⟨D,C,size,⟨?_,?_⟩,?_,?_⟩
  · intro z hz
    obtain ⟨a,b,c⟩ := mem_filter.mp hz
    exact ⟨b,c,(strong.1 z a).2.2⟩
  · intro e he s t l p w hs len h
    obtain ⟨d,hd,b⟩ := strong.2 e (sdiff_subset he) s t l p w hs len
      (fun x hx => ⟨sdiff_subset (h x hx).1,(h x hx).2⟩)
    exact ⟨d,hd,mem_filter.mpr ⟨b,he,(h d hd).1⟩⟩
  · apply ((card_filter_le _ _).trans budget).trans
    rw [← mul_assoc,mul_comm D.card]
    exact Nat.mul_le_mul_right f size
  · intro d hd
    obtain ⟨i,j⟩ := mem_sdiff.mp hd
    have bound : (fathers B d).card ≤ 2*f := le_of_not_gt fun h => j (mem_filter.mpr ⟨i,h⟩)
    refine (card_le_card ?_).trans bound
    exact image_mono Prod.fst (filter_subset_filter _ (filter_subset _ _))

def Size (n m k f : ℕ) :=
  m ≤ 32*k*n*f ∨ m^k ≤ (48*k^2)^k * n^(k+1) * f^(k/2)

theorem arithmetic (hk : 0 < k) (hf : 0 < f)
    (size : m ≤ 16*k*n*q) (b : q^k ≤ n * P k (2*f) ^ (k/2)) :
    m^k ≤ (48*k^2)^k * n^(k+1) * f^(k/2) := by
  have base : P k (2*f) ≤ (3*k)^2 * f := by
    unfold P
    have h : k * (2*f) + 1 ≤ 3*k*f := by
      have := Nat.mul_pos hk hf
      nlinarith
    apply (Nat.mul_le_mul_right _ h).trans
    nlinarith [Nat.zero_le (k^2*f)]
  have a : P k (2*f) ^ (k/2) ≤ (3*k)^k * f^(k/2) := by
    apply (Nat.pow_le_pow_left base _).trans
    rw [mul_pow,← pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
  calc
    _ ≤ (16*k*n*q)^k := Nat.pow_le_pow_left size _
    _ = (16*k*n)^k * q^k := mul_pow _ _ _
    _ ≤ (16*k*n)^k * (n * ((3*k)^k * f^(k/2))) :=
      Nat.mul_le_mul_left _ (b.trans (Nat.mul_le_mul_left _ a))
    _ = _ := by rw [pow_succ n, show (48 : ℕ) = 16 * 3 by decide]; simp only [mul_pow]; ring

variable [Fintype V] [Fintype E]

theorem theorem41 (hn : 0 < Fintype.card V) (hk : 0 < k) (hf : 0 < f)
    (strong : G.Strong H B (2*k)) (budget : B.card ≤ H.card*f) :
    Size (Fintype.card V) H.card k f := by
  obtain ⟨D,C,half,h,b,loc⟩ := prune strong hf budget
  let n := Fintype.card V
  let R := 4*(k*n)
  have pos : 0 < R := Nat.mul_pos (by decide) (Nat.mul_pos hk hn)
  let q := D.card / R
  have rem : D.card < R*(q+1) := by
    have := Nat.mod_lt D.card pos
    have eq := Nat.mod_add_div D.card R
    rw [mul_add,mul_one]
    unfold q
    omega
  by_cases a : 2*(2*f) ≤ q
  · right
    have hq : 0 < q := by omega
    have le := combine hn hk h b loc hq a (Nat.mul_div_le D.card R)
    apply arithmetic hk hf _ le
    calc
      _ ≤ 2*(R*(q+1)) := half.trans (Nat.mul_le_mul_left _ rem.le)
      _ ≤ 2*(R*(2*q)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by unfold R n; ring
  · left
    calc
      _ ≤ 2*(R*(q+1)) := half.trans (Nat.mul_le_mul_left _ rem.le)
      _ ≤ 2*(R*(4*f)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by unfold R n; ring

open scoped ENNReal
variable {w : E → ℝ≥0∞}

theorem theorem14 (G : Graph V E) (hw : Monotone w) (hn : 0 < Fintype.card V)
    (hk : 0 < k) (hf : 0 < f) (D : Finset E) :
    let H := greedy (G.test₁ w f (2*k-1)) D
    G.EFT w D H f (2*k-1) ∧ Size (Fintype.card V) H.card k f := by
  obtain ⟨a,_,b,c⟩ := G.lemma31 hw f hk D
  exact ⟨a,theorem41 hn hk hf b c⟩

theorem theorem16_size (G : Graph V E) (hw : Monotone w) (hn : 0 < Fintype.card V)
    (hk : 0 < k) (hf : 0 < f) (D : Finset E) :
    let H := greedy (G.test₂ f (2*k-1)) D
    G.EFT w D H f (2*k-1) ∧ Size (Fintype.card V) H.card k ((2*k-1)*f) := by
  obtain ⟨a,_,b,c⟩ := G.lemma32 hw f hk D
  exact ⟨a,theorem41 hn hk (Nat.mul_pos (by omega) hf) b c⟩

end PartialEFT.Graph
