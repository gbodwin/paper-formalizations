import ReachabilityPreservers.Incidence
namespace ReachabilityPreservers.MDGC
open Finset Density
variable {V : Type*} [LinearOrder V] {h : ℕ} {t : Tree V} {G Q : Graph V} {r : V}

def count (h : ℕ) := 4*(h+1)
def loss (h m : ℕ) := 16*count h*(levels m+1)
def budget (t : Tree V) (h j : ℕ) : ℚ := count h * (2^j*cost t)
def repeatAt (t : Tree V) (h j : ℕ) := copies (inflate (2^j) t) (count h)
def round (t : Tree V) (h : ℕ) (Q : Graph V) :=
  let i := index t Q
  (plan (band t Q i) (budget t h i) (repeatAt t h i)).edges

omit [LinearOrder V] in
theorem repeated (ok : Valid h t) (j : ℕ) :
    Valid h (repeatAt t h j) ∧ cost (repeatAt t h j) ≤ budget t h j ∧
    size (repeatAt t h j) = count h*(size t+1)+1 := by
  obtain ⟨a,b⟩ := inflate_valid ok (show (1:ℚ) ≤ 2^j from one_le_pow₀ (by norm_num))
  have valid (m : ℕ) : Valid h (copies (inflate (2^j) t) m) := by
    induction m with
    | zero => trivial
    | succ m ih => exact ⟨a,ih⟩
  rw [repeatAt,(copy_stat _ _).1,(copy_stat _ _).2,inflate_size]
  exact ⟨valid _,mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _),rfl⟩

theorem band_hit (ok : Valid h t) (j : ℕ) (p) (m : p ∈ band t Q j) :
    3/4 ≤ hit (false,p.1) (repeatAt t h j) ∧ 3/4 ≤ hit (true,p.2) (repeatAt t h j) := by
  have a := (mem_filter.mp m).2
  have l : (1:ℚ) ≤ 2^j := one_le_pow₀ (by norm_num)
  have step (g : Label V) (u : strength t p ≤ mass g t) : 3/4 ≤ hit g (repeatAt t h j) :=
    amplified (inflate_valid ok l).1 g
      ((le_min le_rfl (a.trans (mul_le_mul_of_nonneg_left u (zero_le_one.trans l)))).trans
        (boost ok g l))
  exact ⟨step _ (min_le_left _ _),step _ (min_le_right _ _)⟩

theorem nonempty_band (ok : Valid h t) (norm : 1 ≤ total t Q) :
    (band t Q (index t Q)).Nonempty := by
  have a := concentration ok norm
  by_contra! m
  rw [m,card_empty,Nat.cast_zero,mul_zero] at a
  exact (mul_pos (zero_lt_one.trans_le norm) (by positivity)).not_ge a

variable [Fintype V]

theorem rounded (ok : Valid h t) (s : Sound G r ∅ t) (norm : 1 ≤ total t Q)
    (pos : 0 < cost t) :
    let A := round t h Q
    valid G Q A ∧ A.card*total t Q ≤ (loss h Q.card:ℚ)*cost t*(served Q A).card := by
  let j := index t Q
  let D := band t Q j
  let M := budget t h j
  let A := round t h Q
  have m : 0 < M := by unfold M budget count; positivity
  obtain ⟨a,b,_⟩ := repeated ok j
  have v := copies_sound (inflate_sound s ((2:ℚ)^j)) (count h)
  obtain ⟨p,u⟩ := both a v (filter_subset _ _) (nonempty_band ok norm) m b (band_hit ok j)
  refine ⟨p,?_⟩
  change (A.card:ℚ)*D.card ≤ 4*M*(served Q A).card at u
  have e : total t Q*2^j ≤ 4*((levels Q.card:ℚ)+1)*D.card := concentration ok norm
  apply le_of_mul_le_mul_right _ (show (0:ℚ) < 2^j by positivity)
  change (A.card:ℚ)*total t Q*2^j ≤ _ * (served Q A).card * _
  calc
    _ = (A.card:ℚ)*(total t Q*2^j) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _)
    _ = 4*((levels Q.card:ℚ)+1)*(A.card*D.card:ℚ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left u (by positivity)
    _ = _ := by unfold M budget loss; push_cast; ring

theorem relative (ok : Valid h t) (s : Sound G r ∅ t) (norm : 1 ≤ total t Q)
    (pos : 0 < cost t) {a b : ℕ} (bound : cost t * a ≤ b*total t Q) :
    let A := round t h Q
    valid G Q A ∧ A.card*a ≤ loss h Q.card*b*(served Q A).card := by
  let A := round t h Q
  obtain ⟨p,y⟩ := rounded ok s norm pos
  refine ⟨p,?_⟩
  have x : (A.card:ℚ)*a ≤ (loss h Q.card:ℚ)*b*(served Q A).card := by
    apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le norm)
    calc
      _ = A.card*total t Q*(a:ℚ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right y (Nat.cast_nonneg _)
      _ = (loss h Q.card:ℚ)*(cost t*a)*(served Q A).card := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bound
        (Nat.cast_nonneg (loss h Q.card))) (Nat.cast_nonneg (served Q A).card)
      _ = _ := by ring
  exact_mod_cast x
end ReachabilityPreservers.MDGC
