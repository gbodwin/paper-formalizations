import MLWAS.HubCover
namespace MLWAS.Continuous.Pack
open Finset
noncomputable section
open scoped Classical
open Repair (bits hubBits)
variable {V : Type} {G : Continuous.Graph V} {H F K : Edges V} {x y z : V}
  {S : Finset V} {d t i j : ℝ} {a b k c N : ℕ} {D : Trip G}

theorem block {f : ℕ → ℝ} (dec : Antitone f) (pos : ∀ i, 0 ≤ f i) (m : ℕ) :
    ∑ k ∈ range (m+2), (2:ℝ)^k * f (first k) ≤ 4 * ∑ i ∈ range (2^m), f i := by
  induction m with
  | zero =>
    norm_num [sum_range_succ,first]
    linarith [dec (show 0 ≤ (1:ℕ) by decide),pos 0]
  | succ m ih =>
    have he : 2^(m+1) = 2^m+2^m := by rw [pow_succ]; omega
    have charge : (2:ℝ)^m * f (2^(m+1)) ≤ ∑ i ∈ range (2^m), f (2^m+i) := by
      simpa using sum_le_sum (s := range (2^m)) (f := fun _ => f (2^(m+1)))
        (g := fun i => f (2^m+i))
        fun i hi => dec (by have := mem_range.mp hi; omega : 2^m+i ≤ 2^(m+1))
    rw [show m.succ+2 = (m+2)+1 by omega,sum_range_succ,first]
    rw [show 2^m.succ = 2^m+2^m from he,sum_range_add _ (2^m) (2^m)]
    rw [he] at charge
    rw [show (2:ℝ)^(m+2) = 4*2^m by ring, mul_assoc]
    linarith

theorem weighted {f : ℕ → ℝ} (dec : Antitone f) (pos : ∀ i, 0 ≤ f i) (L : ℕ) :
    ∑ k ∈ range (depth L), (2:ℝ)^k * f (first k) ≤ 4 * ∑ i ∈ range L, f i := by
  unfold depth
  split
  next h =>
    rcases (show L = 0 ∨ L = 1 by omega) with rfl|rfl
    · simp
    · simp [first]; linarith [pos 0]
  next h =>
    have lt : 2^Nat.log 2 (L-1) < L := by
      have q := Nat.pow_log_le_self 2 (show L-1 ≠ 0 by omega)
      omega
    exact (block dec pos _).trans (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (range_mono lt.le) fun i _ _ => pos i) (by norm_num))

variable [Fintype V]
def logCost (G : Graph V) :=
  2*factor G + 4*levels G*(hubBits V+1) + Cube.logs V

def cheaper (H K : Edges V) := if H.card ≤ K.card then H else K
def choose (G : Graph V) (S : Finset V) (H : Edges V) :=
  cheaper (solve G S) (cheaper (few G S) H)

omit [Fintype V] in
theorem picked (ok : Spans G H (2*G.W) S) (ok' : Spans G K (2*G.W) S) :
    Spans G (cheaper H K) (2*G.W) S ∧ (cheaper H K).card = min H.card K.card := by
  unfold cheaper; split
  next h => exact ⟨ok,(min_eq_left h).symm⟩
  next h => exact ⟨ok',(min_eq_right (le_of_not_ge h)).symm⟩

def price (V : Type) [Fintype V] (a b : ℕ) :=
  let k := (Cube.tunedSize V).k
  min ((Fintype.card V:ℝ)*Real.sqrt a) (min ((a:ℝ)*b) (((k:ℝ)*k)*b))

theorem price_mono (V : Type) [Fintype V] (u : a ≤ b) (v : k ≤ c) :
    price V a k ≤ price V b c := by unfold price; dsimp only; gcongr

theorem local_bound (out : Cube.Result G (Cube.tunedSize V) S H) :
    Spans G (choose G S H) (2*G.W) S ∧ ∀ K, Spans G K (2*G.W) S →
      ((choose G S H).card:ℝ) ≤ logCost G * price V (active G S).card K.card := by
  obtain ⟨v,l⟩ := solver G S
  obtain ⟨u,q⟩ := few_spec G S
  obtain ⟨r,b⟩ := Cube.result_spec out
  obtain ⟨m,t⟩ := picked u r
  obtain ⟨p,a⟩ := picked v m
  refine ⟨p,?_⟩
  intro K ok
  let k := (Cube.tunedSize V).k
  have high : 2*(factor G:ℝ) ≤ logCost G := by
    exact_mod_cast (show 2*factor G ≤ logCost G by unfold logCost; omega)
  have low : 4*(levels G:ℝ)*(hubBits V+1:ℝ) ≤ logCost G := by
    exact_mod_cast (show 4*levels G*(hubBits V+1) ≤ logCost G by unfold logCost; omega)
  have cube : (Cube.logs V:ℝ) ≤ logCost G := by
    exact_mod_cast (show Cube.logs V ≤ logCost G by unfold logCost; omega)
  unfold choose
  rw [a,t,Nat.cast_min,Nat.cast_min]
  unfold price
  dsimp only
  rw [mul_min_of_nonneg _ _ (by positivity : (0:ℝ) ≤ logCost G),
    mul_min_of_nonneg _ _ (by positivity : (0:ℝ) ≤ logCost G)]
  apply min_le_min
  · apply l.trans
    rw [mul_assoc (2*(factor G:ℝ))]
    gcongr
  apply min_le_min
  · apply (q K ok).trans
    convert mul_le_mul_of_nonneg_right low
      (show (0:ℝ) ≤ (active G S).card * (K.card:ℝ) by positivity) using 1; ring
  · apply (Nat.cast_le (α:=ℝ) |>.mpr (b K ok)).trans
    push_cast
    rw [mul_assoc (Cube.logs V:ℝ)]
    gcongr

def count (G : Graph V) (T : ℕ → Finset V) (i : ℕ) := (active G (T i)).card
omit [Fintype V] in
theorem antitone_count (G : Graph V) {T : ℕ → Finset V} (nested : Antitone T) :
    Antitone (count G T) := by
  intro i j ij
  apply card_le_card
  intro x hx
  obtain ⟨a,y,b,u,q⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨nested ij a,y,nested ij b,u,q⟩

end
end MLWAS.Continuous.Pack

