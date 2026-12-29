import Cost.Chain
namespace Directed.Serial
open Maker Adaptive Difference Finset Ties Online
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    {K : ℕ} {P R : Finset (Pair V)} {U Z : Finset V} {w : Family V} {B : ℚ}

structure Ready (G : V → V → Prop) (K : ℕ) (P : Finset (Pair V)) (U : Finset V)
    (w : Family V) (B : ℚ) : Prop extends Stable G K P U w B where
  full : ∀ j ∈ P, ∀ i, Whole K (w j i)
  ceiling : B * 4^P.card ≤ (4:ℚ)^(Fintype.card V^2)

theorem start (hk : 0 < K) :
    Ready G K (initial G K) univ (fun _ _ => 1/K) (1/K) := by
  have e := Difference.init G hk
  refine ⟨e,fun _ _ _ => e.grid,?_⟩
  apply (mul_le_of_le_one_left (by positivity) (div_le_self zero_le_one
    (by exact_mod_cast hk : (1:ℚ) ≤ K))).trans
  exact pow_le_pow_right₀ (by norm_num) (Fair.card_bound _)

variable (past : List (Finset V)) (log : Log V)
def contest (K : ℕ) (P : Finset (Pair V)) (U : Finset V) (w : Family V) (B : ℚ) :=
  let z := Online.cache P (propose (Difference.policy G) past log P U w B)
  let r := booth (Fintype.card V) (wires P U (table K w)) (wires P U (table K z))
  let out := if r.1 then (z,4*B) else (w,B)
  (out,r.2)

theorem contest_spec (s : Ready G K P U w B) (hk : 0 < K) (kn : K ≤ Fintype.card V) :
    let n := Fintype.card V
    let out := contest G past log K P U w B
    out.1 = Ties.cached (Difference.policy G) past log (logarithmic n) P U w B ∧
    out.2 ≤ cost n := by
  have v := candidate G past log s.toStable
  obtain ⟨e,fee⟩ := booth_spec s.toStable v hk kn
  simp only [contest,Ties.cached,Online.cache_eq,e]
  exact ⟨trivial,fee⟩

theorem next (s : Ready G K P U w B) (cmp : ℚ → ℚ → Bool) :
    let e := Ties.cached (Difference.policy G) past log cmp P U w B
    Stable G K P U e.1 e.2 ∧ (∀ j ∈ P, ∀ i, Whole K (e.1 j i)) ∧
    ∀ j ∈ P, ∀ Z ⊆ U, Ready G K (P.erase j) Z e.1 e.2 := by
  have h := s.toStable
  have u := transition G past log h (Subset.refl P) (Subset.refl U) cmp
  have d {j} (hj : j ∈ P) : P.card = (P.erase j).card + 1 := by
    have := card_pos.mpr ⟨j,hj⟩
    rw [card_erase_of_mem hj]; omega
  let e := Ties.cached (Difference.policy G) past log cmp P U w B
  have grid : ∀ j ∈ P, ∀ i, Whole K (e.1 j i) := by
    unfold e
    rw [Ties.same]
    simp only [refresh]
    split
    · exact proposal G past log h.grid h.valid h.pos h.entry
    exact s.full
  refine ⟨u,grid,fun j hj Z hz =>
    ⟨transition G past log h (erase_subset ..) hz cmp,fun i hi => grid i (mem_of_mem_erase hi),?_⟩⟩
  have b := s.ceiling
  rw [d hj,pow_succ] at b
  have pos : 0 ≤ B := Rat.cast_nonneg.mp s.pos
  rw [Ties.same]
  simp only [refresh]
  split <;> nlinarith [mul_nonneg pos (by positivity : (0:ℚ) ≤ 4^(P.erase j).card)]
end Directed.Serial
