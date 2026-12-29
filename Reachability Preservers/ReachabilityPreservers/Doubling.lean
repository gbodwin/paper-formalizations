import ReachabilityPreservers.Tickets
namespace ReachabilityPreservers.Thin
open Finset
variable {V : Type*} [DecidableEq V] {G H C : Graph V} {w : Level V} {j b : ℕ}

def raiseOn (w : Level V) (C : Graph V) : Level V :=
  fun e => if e ∈ C then w e + 1 else w e

theorem growth (sub : C ⊆ G) (w : Level V) :
    weight (raiseOn w C) G = weight w G + weight w C := by
  have h : weight w C = ∑ e ∈ G, if e ∈ C then 2^w e else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub]
    rfl
  rw [h,weight,weight,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases z : e ∈ C <;> simp [raiseOn,z,pow_succ,Nat.mul_two]

structure State (G H : Graph V) (b j : ℕ) (w : Level V) : Prop where
  capacity : weight w G ≤ (j+1)*2^b
  level : ∀ e ∈ H, w e ≤ b
  progress : j ≤ ∑ e ∈ H, w e

omit [DecidableEq V] in
theorem State.limit (a : State G H b j w) : j ≤ H.card*b :=
  a.progress.trans (by simpa using sum_le_card_nsmul H w b a.level)

omit [DecidableEq V] in
theorem initial (h : G.card ≤ 2^b) (H : Graph V) : State G H b 0 (fun _ => 0) :=
  ⟨by simpa [weight] using h,by simp,by simp⟩

theorem advance (a : State G H b j w) (sub : C ⊆ G) (low : weight w C < 2^b)
    (hit : ∃ e ∈ H, e ∈ C) : State G H b (j+1) (raiseOn w C) := by
  constructor
  · rw [growth sub,add_mul (j+1),one_mul]
    exact Nat.add_le_add a.capacity low.le
  · intro e he
    by_cases m : e ∈ C
    · have u : 2^w e ≤ weight w C := single_le_sum (f := fun e => 2^w e) (fun _ _ => Nat.zero_le _) m
      have lt : w e < b := by
        by_contra! z
        exact low.not_ge ((Nat.pow_le_pow_right (by decide) z).trans u)
      simpa [raiseOn,m] using (Nat.succ_le_of_lt lt)
    simp [raiseOn,m,a.level _ he]
  · apply Nat.succ_le_of_lt
    apply a.progress.trans_lt
    obtain ⟨e,h,m⟩ := hit
    exact sum_lt_sum (fun z _ => by unfold raiseOn; split <;> omega)
      ⟨e,h,by simp [raiseOn,m]⟩

variable [Fintype V] {P : Graph V} {r k : ℕ}
open scoped Classical

def bad (G P : Graph V) (w : Level V) (k b : ℕ) {n : ℕ} (x : Fin n → Ticket V) : Prop :=
  ∃ C ∈ family G P k, 2^b ≤ weight w C ∧ Miss (draw x) C

def space (G : Graph V) (w : Level V) (b j r : ℕ) :=
  rows ((j+1)*r) (pool w G ((j+1)*2^b-weight w G))

theorem bad_count (a : State G H b j w) (P : Graph V) (k r : ℕ) :
    let R := space G w b j r
    2^r * (R.filter (bad G P w k b)).card ≤ P.card * 2^k * R.card := by
  let R := space G w b j r
  let F := (family G P k).filter (fun C => 2^b ≤ weight w C)
  let X := fun C => R.filter (fun x => Miss (draw x) C)
  have sub : R.filter (bad G P w k b) ⊆ F.biUnion X := by
    intro x hx
    obtain ⟨m,C,h,l,u⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨C,mem_filter.mpr ⟨h,l⟩,mem_filter.mpr ⟨m,u⟩⟩
  have h (C) (m : C ∈ F) : 2^r * (X C).card ≤ R.card := by
    obtain ⟨s,t⟩ := mem_filter.mp m
    obtain ⟨_,_,l⟩ := mem_biUnion.mp s
    obtain ⟨U,_,rfl⟩ := mem_image.mp l
    exact miss_count w _ _ _ _ (filter_subset _ _) t (Nat.succ_pos _)
      (Nat.add_sub_of_le a.capacity)
  apply (Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)).trans
  rw [mul_sum]
  apply (sum_le_sum h).trans
  rw [sum_const,Nat.nsmul_eq_mul]
  exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (count_family _ _ _))

end ReachabilityPreservers.Thin
