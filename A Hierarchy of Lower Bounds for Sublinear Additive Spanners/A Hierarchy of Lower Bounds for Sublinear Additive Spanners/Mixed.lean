import Packing
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option autoImplicit false
open SimpleGraph
open scoped Classical
noncomputable section
namespace Mixed36
variable {K m : ℕ}

def den (K : ℕ) := 2^(K+1)-1
def power (K : ℕ) := 1+1/((2:ℝ)^(K+1)-1)

/-- The exact mixed inequality, including the required reachability. -/
def Meets {V : Type} (G S : SimpleGraph V) (K : ℕ) (C ε : ℝ) :=
  S ≤ G ∧ ∀ x y, G.Reachable x y →
    S.Reachable x y ∧
    (S.dist x y : ℝ) ≤ (1+ε)*G.dist x y + ((4*(K:ℝ)+C)/ε)^(K-1)

theorem grows (hk : 6 ≤ K) : 3*(5*K+2)+1 ≤ den K := by
  unfold den
  induction K,hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ _ (k+1)];omega

theorem enough (hk : 6 ≤ K) (hm : 2 ≤ m) :
    2*(m^2+1)^(5*K+2) ≤ m^den K := by
  have h : m^2+1 ≤ m^3 := by
    have s := Nat.mul_le_mul_left (m^2) hm
    have a := Nat.le_self_pow (by decide : 2 ≠ 0) m
    rw [pow_succ m 2]
    omega
  calc
    _ ≤ m*(m^3)^(5*K+2) := Nat.mul_le_mul hm (Nat.pow_le_pow_left h _)
    _ = m^(3*(5*K+2)+1) := by rw [pow_succ' m (3*(5*K+2)),pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (grows hk)

theorem size_power (hk : 6 ≤ K) (hm : 2 ≤ m) :
    ((m^den K : ℕ):ℝ)^power K = (m^den K:ℕ)*(m:ℝ) := by
  have ep : 0 < den K := by have := grows hk;omega
  have hp : (0:ℝ) < den K := by exact_mod_cast ep
  have he : (den K:ℝ) = (2:ℝ)^(K+1)-1 := by
    unfold den
    rw [Nat.cast_sub (by exact Nat.one_le_pow _ _ (by decide))]
    push_cast
    rfl
  have mp : 0 < m := by omega
  unfold power
  rw [← he,Real.rpow_add (by positivity),Real.rpow_one,Nat.cast_pow,
    ← Real.rpow_natCast_mul (by positivity),mul_one_div_cancel hp.ne',Real.rpow_one]

theorem expensive (hk : 6 ≤ K) (hm : 2 ≤ m) {A : ℝ} (ha : 4*A < m)
    {e : ℕ} (he : m^den K * m^2 ≤ 4*e) :
    A*((m^den K:ℕ):ℝ)^power K < e := by
  rw [size_power hk hm]
  have mp : 0 < m := by omega
  have h := mul_lt_mul_of_pos_right ha
    (by positivity : (0:ℝ) < (m^den K:ℕ)*(m:ℝ))
  have q : ((m^den K:ℕ):ℝ)*(m:ℝ)^2 ≤ 4*e := by exact_mod_cast he
  linarith only [h,q]

theorem rate (hk : 6 ≤ K) {C : ℝ} (hc : 0 ≤ C) (h : C ≤ K) :
    0 ≤ (4*(K:ℝ)+C)/(5*K) ∧ (4*(K:ℝ)+C)/(5*K) ≤ 1 := by
  have hp : 0 < K := by omega
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩

theorem rigid {V : Type} {G S : SimpleGraph V} (hk : 6 ≤ K)
    {C : ℝ} (hc : 0 ≤ C) (h : C ≤ K) (safe : SparseCycles G (5*K+2))
    (hs : Meets G S K C (5*K)) : S = G := by
  apply forced safe hs.1
  intro x y e
  obtain ⟨r,l⟩ := hs.2 x y e.reachable
  rw [dist_eq_one_iff_adj.mpr e,Nat.cast_one,mul_one] at l
  obtain ⟨a,b⟩ := rate hk hc h
  have u : (S.dist x y:ℝ) ≤ 5*K+2 := by linarith only [l,pow_le_one₀ (n := K-1) a b]
  exact ⟨r,by exact_mod_cast u⟩

/-- Failure already for one admissible epsilon at each sufficiently large fixed depth.
    A can absorb the radius, depth and any size constant, even after K is fixed. -/
theorem counterexample (K : ℕ) (hk : 6 ≤ K) (C : ℝ) (hc : 0 ≤ C) (h : C ≤ K)
    (R : ℝ) (hr : 4 ≤ R) (A : ℝ) (N : ℕ) :
    0 < 5*(K:ℝ) ∧ (4*(K:ℝ)+C)/(5*K) < R ∧
    ∃ n : ℕ, N ≤ n ∧ 0 < n ∧ ∃ G : SimpleGraph (Fin n),
      SparseCycles G (5*K+2) ∧ ∀ S, Meets G S K C (5*K) →
        S = G ∧ A*(n:ℝ)^power K < S.edgeFinset.card := by
  have kp : 0 < K := by omega
  obtain ⟨b,hb⟩ := exists_nat_gt (4*A)
  let m := b+N+2
  have hm : 2 ≤ m := by unfold m;omega
  have ha : 4*A < m := hb.trans_le (Nat.cast_le.mpr (by unfold m;omega))
  have ep : 0 < den K := by have := grows hk;omega
  have mn := Nat.le_self_pow ep.ne' m
  let n := m^den K
  obtain ⟨G,safe,denseG⟩ := dense (Fin n) (m^2) (5*K+2) (by omega)
    (by rw [Fintype.card_fin];exact enough hk hm)
  rw [Fintype.card_fin] at denseG
  refine ⟨by positivity, (rate hk hc h).2.trans_lt (by linarith),
    n, (show N ≤ m by unfold m;omega).trans mn, lt_of_lt_of_le (by omega) mn, G, safe, ?_⟩
  intro S hs
  have eq := rigid hk hc h safe hs
  subst S
  exact ⟨rfl,expensive hk hm ha denseG⟩

/-- No absolute nonnegative numerator slack works, even allowing a
    separate size constant and onset in n for each fixed large K. -/
theorem no_unrestricted (C : ℝ) (hc : 0 ≤ C) (R : ℝ) (hr : 4 ≤ R) :
    ¬ ∃ K₀ : ℕ, ∀ K ≥ K₀, ∃ (A : ℝ) (N : ℕ), ∀ n ≥ N, 0 < n →
        ∀ G : SimpleGraph (Fin n), ∃ S : SimpleGraph (Fin n),
          (S.edgeFinset.card:ℝ) ≤ A*(n:ℝ)^power K ∧
          ∀ ε : ℝ, 0 < ε → (4*(K:ℝ)+C)/ε < R → Meets G S K C ε := by
  rintro ⟨k,f⟩
  obtain ⟨l,hl⟩ := exists_nat_gt C
  let K := k+l+6
  obtain ⟨A,N,p⟩ := f K (by unfold K;omega)
  obtain ⟨pos,adm,n,hn,hp,G,_,bad⟩ := counterexample K (by unfold K;omega) C hc
    (hl.le.trans (Nat.cast_le.mpr (by unfold K;omega))) R hr A N
  obtain ⟨S,size,fit⟩ := p n hn hp G
  exact (bad S (fit _ pos adm)).2.not_ge size
end Mixed36
end
