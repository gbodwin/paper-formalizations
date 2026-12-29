import Directed.Lattice
namespace Directed.Cost
open Program Witness Finset
variable {V J : Type} [Fintype V] [LinearOrder V] [Fintype J] [LinearOrder J]
    (G : V → V → Prop) [DecidableRel G] (pair : J → V × V) {P Q R k : ℕ}

/-- Universal property over the initial, intermediate and terminal states
of exactly the epoch recurrence used by Program.loop. -/
def throughout (ε F : ℚ) (D : ℕ) (coin : Tape) (ok : Finset V → (J → V → ℚ) → ℚ → Prop) :
    ℕ → Finset V → (J → V → ℚ) → ℚ → Prop
  | 0,A,u,b => ok A u b
  | k+1,A,u,b => ok A u b ∧ (0 < mass A u →
      let z := Program.one G pair A u b ε F D (coin k)
      throughout ε F D coin ok k z.1 z.2 (4*b))

theorem step_grid (U : Finset V) (w : J → V → ℚ) (B ε F : ℚ) (D : ℕ)
    (coin : ℕ → ℕ → Bool) (h : P ≤ R) (hw : ∀ i x, Grid P R (w i x)) :
    ∀ i x, Grid P (4*R) ((Program.one G pair U w B ε F D coin).2 i x) := by
  intro i x
  simp only [Program.one,table_eq,Program.next,replace]
  split_ifs
  · exact (hw i x).four
  · exact .zero ..
  · exact (Grid.one P).weaken (by omega)

theorem states (ε F : ℚ) (D : ℕ) (coin : Tape) (A : Finset V) (w : J → V → ℚ) (B : ℚ)
    (h : P ≤ R) (hb : Grid P R B) (hw : ∀ j x, Grid P R (w j x))
    {T : ℕ} (ht : 4^k*R ≤ T) :
    throughout G pair ε F D coin
      (fun _ u b => Grid P T b ∧ ∀ j x, Grid P T (u j x)) k A w B := by
  induction k generalizing A w B R with
  | zero =>
    simp only [pow_zero,one_mul] at ht
    exact ⟨hb.weaken ht,fun j x => (hw j x).weaken ht⟩
  | succ k ih =>
    rw [throughout]
    have hr : R ≤ T := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 4^(k+1))).trans ht
    refine ⟨⟨hb.weaken hr,fun j x => (hw j x).weaken hr⟩,fun _ => ?_⟩
    exact ih _ _ _ (by omega : P ≤ 4*R) hb.four (step_grid G pair A w B ε F D (coin k) h hw)
      (by rwa [pow_succ,mul_assoc] at ht)

def scale (n b : ℕ) := b+4*(n+1)+7
def radix (n b : ℕ) := 2^(scale n b)

theorem scale_bounds (n b : ℕ) :
    2^b ≤ radix n b ∧ 96 ≤ radix n b ∧ n+1 ≤ radix n b ∧
    4^(depth n) ≤ radix n b ∧ 2^(4*depth n) ≤ radix n b ∧
    depth n^2+1 ≤ radix n b := by
  have hm := depth_limit n
  have ea : 2^(4*(n+1)+7) ≤ radix n b := Nat.pow_le_pow_right (by decide) (by unfold scale; omega)
  have eb : 2^(n+1) ≤ radix n b := Nat.pow_le_pow_right (by decide) (by unfold scale; omega)
  have ec : 2^(4*depth n) ≤ radix n b := Nat.pow_le_pow_right (by decide) (by unfold scale; omega)
  have ed : n+1 ≤ 2^(n+1) := Nat.lt_two_pow_self.le
  refine ⟨Nat.pow_le_pow_right (by decide) (by unfold scale; omega),?_,ed.trans eb,?_,ec,?_⟩
  · exact (show 96 ≤ 2^7 by decide).trans ((Nat.pow_le_pow_right (by decide) (by omega)).trans ea)
  · rw [show 4=2^2 from rfl,← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans ec
  calc
    _ ≤ (2^(n+1))^2 + 1 := by gcongr; omega
    _ ≤ 2^(4*(n+1)+7) := by
      rw [← pow_mul]
      exact Nat.succ_le_of_lt (pow_lt_pow_right₀ (by decide) (by omega))
    _ ≤ _ := ea

theorem initial_grid (hp : 0 < P) (hq : 0 < Q) (hl : Q ≤ P) :
    Grid P P (1/((P:ℚ)/Q)) := by
  exact ⟨Q,hl,by field_simp⟩

theorem run_grid (P Q b : ℕ) (hp : 0 < P) (hq : 0 < Q) (hl : Q ≤ P) (hs : P ≤ 2^b)
    (F : ℚ) (coin : Tape) :
    let n := Fintype.card V
    let L := (P:ℚ)/Q
    let S := demands G L
    throughout G S.get (1/L) F (depth n^2) coin
      (fun _ u z => Grid P (radix n b ^ 2) z ∧ ∀ j x, Grid P (radix n b ^ 2) (u j x))
      (depth n) univ (fun _ _ => 1/L) (1/L) := by
  have h := initial_grid hp hq hl
  have he := scale_bounds (Fintype.card V) b
  apply states G _ _ _ _ _ _ _ _ le_rfl h (fun _ _ => h)
  rw [sq]
  exact Nat.mul_le_mul he.2.2.2.1 (hs.trans he.1)
end Directed.Cost
