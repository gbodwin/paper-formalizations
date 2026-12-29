import VFTEmulators.JointRange

namespace VFTEmulators.Bern
open Finset
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 800000

variable {V : Type} [DecidableEq V] [Fintype V] {G : Graph V} {N : V → Finset V}
  {x y : V} {F : Finset V} {d f : ℕ} {four : Bool}
local notation "n₀" => Fintype.card V

theorem zeroStretch (four : Bool) (e : Adj G x y) (ok : Legal G 0 N) :
    prob (coins V) (chance four n₀ 0) (fun A => Additive G (output N A) 0 (slack four)) = 0 := by
  unfold prob
  apply sum_eq_zero
  intro A _
  split
  next h =>
    have a := nonemptyOutput e h
    have b := edges ok A
    have nz : A.card ≠ 0 := by omega
    simp [mass,chance,raw,zero_pow nz]
  exact rfl

theorem tiny (ok : Legal G d N) (hn : n₀ ≤ 1) (four : Bool) (f : ℕ) :
    prob (coins V) (chance four n₀ d) (joint G N four f d) = 1 := by
  have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hn
  have w : coins V = ∅ := by
    apply eq_empty_of_forall_notMem
    intro q
    obtain ⟨⟨i,j⟩,rfl⟩ := Sym2.mk_surjective q
    simp [coins,Function.uncurry,Subsingleton.elim i j]
  have l (i : V) : N i = ∅ := by
    apply eq_empty_of_forall_notMem
    intro j m
    exact (goodPick ok i m).1.1 (Subsingleton.elim i j)
  have e : joint G N four f d ∅ := by
    constructor
    · intro F _ i j hi _
      rw [Subsingleton.elim j i]
      simp [cost,self _ _ hi]
    have u : Real.log n₀ = 0 := by
      rcases (show n₀ = 0 ∨ n₀ = 1 by omega) with h|h <;> simp [h]
    simp [output,scaffold,l,u]
    ext; simp
  simp [w,prob,e,mass]

theorem sectionSix (ok : Legal G d N) (hn : 2 ≤ n₀) (hf : 1 ≤ f)
    (eq : d = threshold four n₀ f) :
    1-1/(n₀:ℝ)-1/(n₀:ℝ)^2 ≤ prob (coins V) (chance four n₀ d) (joint G N four f d) :=
  jointBound ok hn hf (eq.symm ▸ corrected four n₀ f)

theorem unclipped (ok : Legal G d N) (hn : 2 ≤ n₀) (hf : 1 ≤ f)
    (h : scaleOK four n₀ f d) (lp : raw four n₀ d ≤ 1) :
    1-1/(n₀:ℝ)-1/(n₀:ℝ)^2 ≤ prob (coins V) (raw four n₀ d) (joint G N four f d) := by
  simpa only [chance,min_eq_right lp] using jointBound ok hn hf h

theorem instantiate (G : Graph V) (four : Bool) (hn : 2 ≤ n₀) (hf : 1 ≤ f) :
    let d := threshold four n₀ f
    ∃ N, Legal G d N ∧
      1-1/(n₀:ℝ)-1/(n₀:ℝ)^2 ≤ prob (coins V) (chance four n₀ d) (joint G N four f d) := by
  intro d
  have ok : Legal G d (pick G d) := picked G d
  exact ⟨_,ok,sectionSix ok hn hf rfl⟩

end
end VFTEmulators.Bern
