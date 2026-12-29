import VFTEmulators.Overlap
namespace VFTEmulators.Record
open Finset
noncomputable section
open scoped Classical
variable {I P : Type} [DecidableEq I] [Fintype I] {T : ℕ}

abbrev Draw (w : I → ℕ) := (i : I) → Fin (w i)

variable {w : I → ℕ}

def chooseSet (x : Draw w) := univ.filter fun i => (x i).val = 0

def part (a : Finset I) (i : I) (x : Fin (w i)) :=
  if i ∈ a then if x.val = 0 then w i else 0 else 1

def score (a : Finset I) (x : Draw w) := ∏ i, part a i (x i)

local notation "M" => Fintype.card (Draw w)

theorem product (hw : ∀ i, 0 < w i) (a b : Finset I) :
    ∑ x : Draw w, score a x * score b x = M * ∏ i ∈ a ∩ b, w i := by
  have test (i : I) (x : Fin (w i)) : x.val = 0 ↔ x = ⟨0,hw i⟩ :=
    ⟨fun e => Fin.ext e,fun e => by rw [e]⟩
  have avg (i : I) : ∑ x : Fin (w i), part a i x * part b i x =
      w i * (if i ∈ a ∩ b then w i else 1) := by
    by_cases l : i ∈ a <;> by_cases r : i ∈ b <;>
      simp [part,l,r,test,ite_mul,mul_ite]
  unfold score
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun i => Fin (w i)) (fun i x => part a i x * part b i x)]
  simp_rw [avg]
  rw [prod_mul_distrib,prod_ite_mem,univ_inter,Fintype.card_pi]
  simp

theorem average (hw : ∀ i, 0 < w i) (a : Finset I) :
    ∑ x : Draw w, score a x = M := by
  have one (x : Draw w) : score ∅ x = 1 := by simp [score,part]
  simpa only [one,mul_one,inter_empty,prod_empty] using product hw a ∅

theorem single (hw : ∀ i, 0 < w i) (i : I) :
    ∑ x : Draw w, (if i ∈ chooseSet x then w i else 0) = M := by
  rw [← average hw {i}]
  apply sum_congr rfl
  intro x _
  unfold score
  rw [prod_eq_single i]
  · simp [chooseSet,part]
  · intro j _ ne
    simp [part,ne]
  simp

def found (s : P → Finset I) (F : Finset P) (U : Finset I) :=
  ∃ p ∈ F, s p ⊆ U

/-- Finite second moment for a single family. The draw retains label i
with probability 1 / w i, independently. No disjointness is assumed. -/
theorem third {F : Finset P} {s : P → Finset I}
    (hw : ∀ i, 0 < w i) (pos : F.Nonempty) (cap : Spread w T F s)
    (ht : 0 < T) (len : ∀ p ∈ F, 3*(s p).card ≤ T) :
    M ≤ 3*(univ.filter fun x : Draw w => found s F (chooseSet x)).card := by
  let X := fun x : Draw w => ∑ p ∈ F, score (s p) x
  let U := univ.filter fun x : Draw w => found s F (chooseSet x)
  have mean : ∑ x ∈ U, X x = F.card*M := by
    calc
      _ = ∑ x, X x := by
        apply sum_subset (filter_subset ..)
        intro x hx no
        apply sum_eq_zero
        intro p hp
        have sub : ¬ s p ⊆ chooseSet x := fun h =>
          no (mem_filter.mpr ⟨hx,p,hp,h⟩)
        obtain ⟨i,hi,notin⟩ := not_subset.mp sub
        simp [chooseSet] at notin
        exact prod_eq_zero (mem_univ i) (by simp [part,hi,notin])
      _ = _ := by unfold X; rw [sum_comm]; simp [average hw]
  have sq : ∑ x, X x ^ 2 ≤ F.card*(M*(3*F.card)) := by
    unfold X
    simp_rw [pow_two,sum_mul_sum]
    rw [sum_comm,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro p hp
    rw [sum_comm]
    simp_rw [product hw]
    rw [← mul_sum]
    exact Nat.mul_le_mul_left M (overlap cap ht hp (len p hp))
  have b := sum_mul_sq_le_sq_mul_sq U (fun _ => 1) X
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one,mean] at b
  have h := b.trans (Nat.mul_le_mul_left U.card ((sum_le_sum_of_subset (subset_univ _)).trans sq))
  have m : 0 < M := Fintype.card_pos_iff.mpr ⟨fun i => ⟨0,hw i⟩⟩
  have f := card_pos.mpr pos
  apply Nat.le_of_mul_le_mul_left _ (show 0 < F.card^2*M by positivity)
  convert h using 1 <;> ring
end
end VFTEmulators.Record
