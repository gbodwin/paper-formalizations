import Cost.Optimize
namespace Directed.Serial
open Finset Difference Maker Adaptive Potential
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    {K : ℕ} {P : Finset (Pair V)} {U : Finset V} {w : Family V} {B : ℚ}

def width (n : ℕ) := 2*n^2+4+n

omit [LinearOrder V] [DecidableRel G] in
theorem cap (s : Ready G K P U w B) (kn : K ≤ Fintype.card V) :
    (2*(1+4*B))*K < (2:ℚ)^width (Fintype.card V) := by
  let n := Fintype.card V
  have p : 0 ≤ B := Rat.cast_nonneg.mp s.pos
  have h : B ≤ 4^n^2 :=
    (le_mul_of_one_le_right p (one_le_pow₀ (by norm_num))).trans s.ceiling
  have q : (1:ℚ) ≤ 4^n^2 := one_le_pow₀ (by norm_num)
  have k : (K:ℚ) < 2^n := by exact_mod_cast kn.trans_lt Nat.lt_two_pow_self
  calc
    _ ≤ ((4:ℚ)^n^2*2^4)*K := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ < ((4:ℚ)^n^2*2^4)*2^n := by gcongr
    _ = _ := by unfold width; rw [pow_add,pow_add,pow_mul]; norm_num [n]

theorem capacity (s : Ready G K P U w B) (kn : K ≤ Fintype.card V) (a b : V) :
    Space K (width (Fintype.card V)) (Difference.matrix G U a b B) := by
  have p : 0 ≤ B := Rat.cast_nonneg.mp s.pos
  have f : ∀ i j, Difference.matrix G U a b B i j ≤ 1+4*B := by
    rintro (_|x|x) (_|y|y) <;> simp only [Difference.matrix,limit]
    all_goals try exact le_rfl
    all_goals split_ifs <;> linarith
  intro i j
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith [f i j,f j i]) (by positivity))
    (cap G s kn)

def source (U : Finset V) (w : Family V) (j : Pair V) :=
  let z := Potential.extend G U j.1 (Maker.seed U (w j))
  encode (price z) (potential z)

theorem seeded (s : Ready G K P U w B) (j : ↥P) :
    Fits (Difference.matrix G U j.val.1 j.val.2 B) (source G U w j.val) ∧
    ∀ i, Whole K (source G U w j.val i) := by
  let v := s.valid
  let u := Maker.seed U (w j.val)
  have seed := Poly.feasible_seed (v.nn j) (v.cap j) (v.far j) s.pos
  have first : Cover G U j.val.1 j.val.2 B u := (paths_iff ..).mp seed
  have m (k) : Whole K (u k) := by
    unfold u Maker.seed; split
    · exact s.full j.val j.property k
    exact Whole.zero
  have r (k) : Whole K (restore U u k) := by
    unfold restore; split
    · exact m k
    exact Whole.one
  have d (k) : Whole K (Program.metric G (restore U u) j.val.1 k) := by
    rcases Program.metric_spec G (restored (U:=U) first.lo) j.val.1 k with e|⟨S,_,e⟩
    · rw [e]; exact Whole.one
    rw [e]
    exact Whole.sum S (fun x _ => r x)
  refine ⟨forward G U _ _ B first.extend (Rat.cast_nonneg.mp s.pos),?_⟩
  rintro (_|x|x)
  · exact Whole.zero
  · exact d x
  exact (d x).add (m x)
end Directed.Serial
