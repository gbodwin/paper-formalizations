prelude
import FlowSupply
namespace Lottery
open JointCover Sample Rounding
variable {X Y A I : Type} {xs : List X} {P : X → Prop} {Q : Y → Prop}
    {N M : Nat} {law : X → List Y}

/-- Equal conditional sample counts preserve the prefix distribution. -/
theorem two_events (h : safe xs P N) (len : ∀ x, (law x).length = M)
    (hM : 0 < M) (ok : ∀ x, P x → safe (law x) Q N) :
    0 < (xs.flatMap law).length ∧
    count (xs.flatMap law) (fun y => ¬ Q y)*N ≤ (xs.flatMap law).length*2 := by
  have hl : (xs.flatMap law).length = xs.length*M := by
    rw [List.length_flatMap]
    change mass xs (fun x => (law x).length) = _
    simp only [len,mconst]
  refine ⟨by rw [hl]; exact Nat.mul_pos h.1 hM,?_⟩
  apply Nat.le_trans (prefix_error (fun x _ => ok x))
  simp only [hl,len,mscale,Nat.mul_two]
  apply Nat.add_le_add_left
  rw [Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ h.2

variable [DecidableEq A]
def padded (M : Nat) (d : I) (S : List I) (as : List A) :=
  (List.range (S.length^(M-as.length))).flatMap fun _ => draw d S as

theorem padded_size {as : List A} (h : as.length ≤ M) (d : I) (S : List I) :
    (padded M d S as).length = S.length^M := by
  rw [padded,List.length_flatMap]
  change mass _ (fun _ => (draw d S as).length) = _
  rw [mconst,List.length_range,length_draw,← Nat.pow_add,Nat.sub_add_cancel h]

theorem preserve {d : I} {S : List I} {as : List A} {good : (A → I) → Prop}
    (hs : 0 < S.length) (h : safe (draw d S as) good N) :
    safe (padded M d S as) good N := by
  have h' := mixture (ls := (List.range (S.length^(M-as.length))).map (fun _ => draw d S as))
    (good := good) (N := N)
    (by rw [List.length_map,List.length_range]; exact Nat.pow_pos hs) (by
      intro l hl
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
      exact h)
  rw [List.flatMap_map] at h'
  exact h'
end Lottery
