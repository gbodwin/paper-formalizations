import Ordered
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Pivot
variable {X : Type} [AddCommGroup X] [Module ℝ X]
structure Form (X : Type) [AddCommGroup X] [Module ℝ X] where
  q : X → ℝ
  B : X → X → ℝ
  zero : q 0 = 0
  diag : ∀ x, B x x = 2*q x
  add : ∀ x y z, B x (y+z) = B x y + B x z
  scale : ∀ x y (t : ℝ), B x (t • y) = t * B x y
  shift : ∀ x y (t : ℝ), q (y + t • x) = q y + t * B x y + t^2*q x

namespace Form
variable (a : Form X)
def project (x y : X) := y + (-(a.B x y)/(2*a.q x)) • x

def test : ℕ → List X → Option X
  | 0,_ => none
  | _+1,[] => none
  | n+1,x::l =>
    if a.q x < 0 then some x
    else if a.q x = 0 then
      match l.find? (fun y => decide (a.B x y ≠ 0)) with
      | some y => some (y + (-(a.q y+1)/a.B x y) • x)
      | none => test n l
    else test n (l.map (a.project x))

def hull (l : List X) := Submodule.span ℝ {x | x ∈ l}

theorem split_axis (x : X) (l : List X) (f : X → X)
    (ok : ∀ y ∈ l, a.B x (f y) = 0 ∧ ∃ t : ℝ, y = f y + t • x)
    {v : X} (hv : v ∈ hull (x::l)) :
    ∃ w ∈ hull (l.map f), a.B x w = 0 ∧ ∃ t : ℝ, v = w + t • x := by
  have bz : a.B x 0 = 0 := by simpa using a.scale x x 0
  induction hv using Submodule.span_induction with
  | mem y hy =>
    rcases List.mem_cons.mp hy with rfl|h
    · exact ⟨0,Submodule.zero_mem _,bz,1,by simp⟩
    · exact ⟨f y,Submodule.subset_span (List.mem_map.mpr ⟨y,h,rfl⟩),ok y h⟩
  | zero => exact ⟨0,Submodule.zero_mem _,bz,0,by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨u,hu,bu,t,rfl⟩ := hy
    obtain ⟨w,hw,bw,s,rfl⟩ := hz
    exact ⟨u+w,Submodule.add_mem _ hu hw,by rw [a.add,bu,bw,add_zero],t+s,
      by rw [add_smul]; abel⟩
  | smul r y _ hy =>
    obtain ⟨u,hu,bu,t,rfl⟩ := hy
    exact ⟨r • u,Submodule.smul_mem _ r hu,by rw [a.scale,bu,mul_zero],r*t,
      by rw [smul_add,mul_smul]⟩

theorem reduce_axis (x : X) (l : List X) (f : X → X) (hx : 0 ≤ a.q x)
    (ok : ∀ y ∈ l, a.B x (f y) = 0 ∧ ∃ t : ℝ, y = f y + t • x)
    (ih : ∀ w ∈ hull (l.map f), 0 ≤ a.q w) :
    ∀ v ∈ hull (x::l), 0 ≤ a.q v := by
  intro v hv
  obtain ⟨w,hw,bw,t,rfl⟩ := a.split_axis x l f ok hv
  rw [a.shift,bw,mul_zero,add_zero]
  exact add_nonneg (ih w hw) (mul_nonneg (sq_nonneg _) hx)

theorem correct (n : ℕ) (l : List X) (hn : l.length ≤ n) :
    match a.test n l with
    | some x => a.q x < 0
    | none => ∀ v ∈ hull l, 0 ≤ a.q v := by
  have nil : ∀ v ∈ hull ([] : List X), 0 ≤ a.q v := by simp [hull,a.zero]
  induction n generalizing l with
  | zero =>
    have : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
    subst l; exact nil
  | succ n ih =>
    cases l with
    | nil => exact nil
    | cons x l =>
      have h := Nat.le_of_succ_le_succ hn
      rw [test]
      by_cases hx : a.q x < 0
      · rw [ite_eq_left hx]; exact hx
      rw [ite_eq_right hx]
      by_cases hz : a.q x = 0
      · rw [ite_eq_left hz]
        cases he : l.find? (fun y => decide (a.B x y ≠ 0)) with
        | some y =>
          have hb : a.B x y ≠ 0 := by simpa using List.find?_some he
          change a.q _ < 0
          rw [a.shift,hz,mul_zero,add_zero,div_mul_cancel₀ _ hb]
          linarith
        | none =>
          dsimp only
          have recu := ih l h
          cases ht : a.test n l <;> rw [ht] at recu
          · apply a.reduce_axis x l id (le_of_not_gt hx)
            · intro y hy
              have by0 := List.find?_eq_none.mp he y hy
              refine ⟨by simpa using by0,0,by simp⟩
            · simpa using recu
          · exact recu
      · rw [ite_eq_right hz]
        have recu := ih (l.map (a.project x)) (by simpa using h)
        cases ht : a.test n (l.map (a.project x)) <;> rw [ht] at recu
        · refine a.reduce_axis x l (a.project x) (le_of_not_gt hx) ?_ recu
          intro y _
          refine ⟨?_, - (-(a.B x y)/(2*a.q x)),?_⟩
          · rw [project,a.add,a.scale,a.diag,div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hz),add_neg_cancel]
          · rw [project,neg_smul,add_neg_cancel_right]
        · exact recu

variable {I : Type} [Fintype I]
def axes (I : Type) [Fintype I] := univ.toList.map (Pi.basisFun ℝ I)
def witness (b : Form (I → ℝ)) := b.test (Fintype.card I) (axes I)

theorem witness_correct (b : Form (I → ℝ)) :
    match b.witness with
    | some x => b.q x < 0
    | none => ∀ x, 0 ≤ b.q x := by
  have h := b.correct (Fintype.card I) (axes I) (by simp [axes])
  unfold witness
  cases he : b.test (Fintype.card I) (axes I) <;> rw [he] at h
  · intro x
    apply h x
    rw [← (Pi.basisFun ℝ I).sum_repr x]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
      (List.mem_map.mpr ⟨i,by simp,rfl⟩))
  · exact h

end Form
end GraphRegularity.Pivot
