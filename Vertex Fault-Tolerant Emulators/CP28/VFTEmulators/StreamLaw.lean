import VFTEmulators.ExactDigits
namespace VFTEmulators.Stream
open Finset Live Length
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {d k : ℕ}
local notation "N" => Fintype.card V

theorem complement {I : Type} [Fintype I] [Nonempty I] (P : I → Prop) :
    avg (fun x => ind (¬ P x)) = 1 - avg (fun x => ind (P x)) := by
  have eq (x) : ind (¬ P x) = 1 + (-1)*ind (P x) := by
    by_cases y : P x <;> simp [ind,y]
  simp_rw [eq]
  rw [average_linear]
  ring

theorem same_law (X : Input V) (f b : ℕ) (hd : 0 < d) (P : Graph V → Prop) :
    avg (fun z : Seed V k (alphabet N k d) =>
      ind (P (scan X f (quick b (exactRule N d k) z)))) =
    avg (fun t : Length.Tape V d k =>
      ind (P (Inter.prefixOnline X f k b d (full hd t)))) := by
  have hq : 0 < alphabet N k d := by unfold alphabet cells bottom;positivity
  let : NeZero (alphabet N k d) := ⟨hq.ne'⟩
  let : Nonempty (Length.Tape V d k) := ⟨fun _ _ => ⟨0,pow_pos hd _⟩⟩
  have h := transfer X f b hd hq (exact_close N k hd) le_rfl
  have a := h P
  have c := h (fun G => ¬P G)
  simp only [mul_zero,add_zero,raw_eq X f b hd] at a c
  rw [complement,complement] at c
  exact le_antisymm a (by linarith)

theorem exact_guarantee {f : ℕ} (X : Input V) (hf : 0 < f) (pk : 0 < k) (hk : k ≤ N) :
    let D := speed N f k
    let Ω := Seed V k (alphabet N k D)
    let out := fun z : Ω => scan X f (quick (32*k*D) (exactRule N D k) z)
    (∀ z : Ω, Emulator X.G (out z) (undirected X.W) f (2*k-1)) ∧
    ∃ E : Finset Ω, (N+1)^7*E.card ≤ Fintype.card Ω ∧
      ∀ z ∉ E, GoodSize N f k D (out z).card := by
  intro D Ω out
  have hd : 0 < D := speed_pos N hf pk
  have hq : 0 < alphabet N k D := by unfold alphabet cells bottom;positivity
  let : NeZero (alphabet N k D) := ⟨hq.ne'⟩
  let bad := fun G : Graph V => ¬GoodSize N f k D G.card
  let E := univ.filter (fun z : Ω => bad (out z))
  refine ⟨fun _ => safe X f _ pk,E,?_,fun z hz => by_contra fun h =>
    hz (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
  have bound : avg (fun z : Ω => ind (bad (out z))) ≤ 1/((N:ℚ)+1)^7 := by
    apply (same_law (k := k) X f (32*k*D) hd bad).trans_le
    have l := raw_rare X hf pk hk
    change avg (fun t : Length.Tape V D k => ind (bad (scan X f (raw (32*k*D) t)))) ≤ _ at l
    simp_rw [raw_eq X f _ hd] at l
    exact l
  rw [avg_event,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm] at bound
  exact_mod_cast bound

theorem split_digits (Q R : ℕ) (hr : 0 < R) :
    ∃ E : Fin Q × Fin R ≃ Fin (Q*R), ∀ x y,
      (E (x,y)).val / R = x.val ∧ (E (x,y)).val % R = y.val := by
  let E : Fin Q × Fin R ≃ Fin (Q*R) :=
    { toFun := fun p => ⟨p.1.val*R+p.2.val,by
        have h := Nat.mul_le_mul_right R p.1.isLt
        rw [Nat.succ_mul] at h
        omega⟩
      invFun := fun z => (⟨z.val/R,(Nat.div_lt_iff_lt_mul hr).mpr z.isLt⟩,⟨z.val%R,Nat.mod_lt _ hr⟩)
      left_inv := by
        rintro ⟨x,y⟩
        apply Prod.ext <;> apply Fin.ext <;> dsimp only <;>
          simp [mul_comm x.val R,Nat.mul_add_div hr,Nat.div_eq_of_lt y.isLt,Nat.mod_eq_of_lt y.isLt]
      right_inv := by intro z;apply Fin.ext;dsimp only;rw [mul_comm,Nat.div_add_mod] }
  refine ⟨E,fun x y => ?_⟩
  exact ⟨congrArg (fun p => p.1.val) (E.symm_apply_apply (x,y)),
    congrArg (fun p => p.2.val) (E.symm_apply_apply (x,y))⟩
end
end VFTEmulators.Stream
