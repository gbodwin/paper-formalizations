import Notes.Discrepancy

noncomputable section
namespace Notes
open Finset
open scoped Classical

def tower : ℕ → ℕ
  | 0 => 1
  | j+1 => 2 ^ tower j

theorem tower_mono : Monotone tower :=
  monotone_nat_of_le_succ fun i => by rw [tower]; exact Nat.lt_two_pow_self.le

theorem tower_start (i : ℕ) : i + 1 ≤ tower i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [tower]
    exact Nat.succ_le_of_lt (lt_of_le_of_lt ih Nat.lt_two_pow_self)

def demand (m k : ℕ) := (m * 4^k)^2

theorem growth (u : ℕ) : u * 4^(u^2) ≤ 2^(2^(2^(2^u))) := by
  have h : u + 1 ≤ 2^u := Nat.lt_two_pow_self
  calc
    _ ≤ 2^u * (2^2)^(u^2) := Nat.mul_le_mul_right _ (Nat.le_of_succ_le h)
    _ = 2^(u + 2*u^2) := by rw [pow_add,pow_mul]
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      calc
        u + 2*u^2 ≤ 4*u^2 := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) u]
        _ ≤ 2^2 * (2^u)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_succ_le h) _)
        _ = 2^(2+u*2) := by rw [pow_add,pow_mul]
        _ ≤ _ := by
          apply Nat.pow_le_pow_right (by decide)
          calc
            _ ≤ 2^u * 2 := by omega
            _ = 2^(u+1) := (pow_succ _ _).symm
            _ ≤ _ := Nat.pow_le_pow_right (by decide) h

theorem tower_steps {m a : ℕ} (h : m ≤ tower a) (i : ℕ) :
    m * 4^(steps (demand m) i) ≤ tower (a + 4*i) := by
  induction i with
  | zero => simpa [steps]
  | succ i ih =>
    rw [steps, pow_add, ← mul_assoc]
    refine (growth _).trans ?_
    rw [show a + 4 * (i+1) = a + 4*i + 4 by omega, tower,tower,tower,tower]
    exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide)
      (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) ih)))

theorem cut_mono {V : Type*} [Fintype V] (R : Mat V V) {i j : ℕ} (h : i ≤ j) :
    topCut i R ≤ topCut j R := by
  let g := frob V V
  let b := atomic (boxes V V)
  refine csSup_le ⟨_,g.zero_mem b i R⟩ ?_
  rintro _ ⟨Q,hQ,he,rfl⟩
  exact le_csSup (g.bounded b j R) ⟨Q,b.mono h hQ,he,rfl⟩

variable {V : Type*}

def total (A : Mat V V) (P : Parts V) := ∑ p ∈ P ×ˢ P, disc A p

def area (p : Pair V) := (p.1.card : ℝ) * p.2.card

def irregular (A : Mat V V) (P : Parts V) (e : ℝ) :=
  (P ×ˢ P).filter fun p => e * area p < disc A p

theorem mass (A : Mat V V) (P : Parts V) (e : ℝ) :
    e * ∑ p ∈ irregular A P e, area p ≤ total A P := by
  rw [mul_sum]
  apply le_trans (b := ∑ p ∈ irregular A P e, disc A p)
  · exact sum_le_sum fun _ h => (mem_filter.mp h).2.le
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => disc_nn _ _

variable [Fintype V]

theorem discrepancy_bound (G : SimpleGraph V) [Nonempty V] {B : Mat V V} {P : Parts V}
    (hp : Separated P) {c : Pair V → ℝ} (hb : OnBlocks B P c)
    {e : ℝ} (he : 0 < e) {r : ℕ} (hr : P.card^2 ≤ r)
    (ha : topCut r (adj G - B) ≤ e * F (adj G)) :
    total (adj G) P < e * (Fintype.card V : ℝ)^2 := by
  apply lt_of_le_of_lt (lemma8 (adj G) B hp hb)
  calc
    _ < (Fintype.card V : ℝ) * (e * Fintype.card V) :=
      mul_lt_mul_of_pos_left
        (lt_of_le_of_lt ((cut_mono _ hr).trans ha) (mul_lt_mul_of_pos_left (adj_size G) he))
        (by positivity)
    _ = _ := by ring

theorem dense (G : SimpleGraph V) [Nonempty V] {e : ℝ} (he : 0 < e) :
    ∃ P : Parts V, Partition P ∧ P.card ≤ tower (4 * rounds e) ∧
      total (adj G) P < e * (Fintype.card V : ℝ)^2 := by
  obtain ⟨k,hk,B,hB,h⟩ := theorem6 (adj G) he (demand 1)
  obtain ⟨P,hp,hc,c,hb⟩ := refine_cut hB
  refine ⟨P,hp,?_,discrepancy_bound G hp.1.1 hb he ?_ h⟩
  · apply le_trans (hc.trans (Nat.pow_le_pow_right (by decide) hk))
    simpa using tower_steps (m := 1) (a := 0) le_rfl (rounds e)
  · simpa [demand] using Nat.pow_le_pow_left hc 2

theorem theorem9 (G : SimpleGraph V) {e : ℝ} (he : 0 < e) :
    ∃ P : Parts V, Partition P ∧ P.card ≤ tower (4 * rounds e) ∧
      total (adj G) P ≤ e * (Fintype.card V : ℝ)^2 := by
  cases isEmpty_or_nonempty V with
  | inl h =>
    exact ⟨∅,⟨⟨by simp [Separated],by simp⟩,isEmptyElim⟩,by simp,by simp [total]⟩
  | inr h =>
    obtain ⟨P,hp,hc,hd⟩ := dense G he
    exact ⟨P,hp,hc,hd.le⟩

theorem theorem10 (G : SimpleGraph V) [Nonempty V] {e : ℝ} (he : 0 < e) :
    ∃ P : Parts V, Partition P ∧ P.card ≤ tower (4 * rounds (e^2)) ∧
      (∑ p ∈ irregular (adj G) P e, area p) < e * (Fintype.card V : ℝ)^2 := by
  obtain ⟨P,hp,hc,hd⟩ := dense G (sq_pos_of_pos he)
  refine ⟨P,hp,hc,lt_of_mul_lt_mul_left ?_ he.le⟩
  rw [← mul_assoc, ← sq]
  exact lt_of_le_of_lt (mass _ _ _) hd
end Notes
