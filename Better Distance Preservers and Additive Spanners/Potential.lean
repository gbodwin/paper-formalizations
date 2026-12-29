import RealSweep
namespace Better.Balls
open Finset
variable {V : Type*} [Fintype V]

noncomputable def realBall (G : SimpleGraph V) (x : V) (r : ℝ) := ball G x ⌊r⌋₊

/-- Only the metric test uses a floor. The potential itself never does. -/
def StopAt (G : SimpleGraph V) (x : V) (β : ℝ) (a t : ℕ) : Prop :=
  let size := fun j : ℕ => (realBall G x (β*4^j)).card
  size (t+1) ≤ 4^a*size t ∧ ∀ i < t, 4^a*size i < size (i+1)

theorem first_stop (G : SimpleGraph V) (x : V) (β : ℝ) {a : ℕ} (ha : 0 < a) :
    ∃ t, StopAt G x β a t ∧ (4^t)^a ≤ Fintype.card V := by
  classical
  let size := fun j : ℕ => (realBall G x (β*4^j)).card
  have acc (t : ℕ) (bad : ∀ i < t, ¬size (i+1) ≤ 4^a*size i) : (4^a)^t ≤ size t := by
    induction t with
    | zero => exact (pow_zero _).le.trans (card_pos.mpr ⟨x,center⟩)
    | succ t ih =>
      rw [pow_succ']
      exact (Nat.mul_le_mul_left _ (ih (fun i hi => bad i (by omega)))).trans
        (Nat.le_of_not_ge (bad t (by omega)))
  have ex : ∃ i, size (i+1) ≤ 4^a*size i := by
    by_contra! h
    have b := acc (Fintype.card V) (fun i _ => (h i).not_ge)
    exact (Nat.lt_pow_self (one_lt_pow₀ (by decide : 1 < (4:ℕ)) ha.ne')).not_ge
      (b.trans (card_le_univ _))
  let t := Nat.find ex
  refine ⟨t,⟨Nat.find_spec ex,fun _ hi => lt_of_not_ge (Nat.find_min ex hi)⟩,?_⟩
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  exact (acc t (fun _ hi => Nat.find_min ex hi)).trans (card_le_univ _)

theorem StopAt.unique {G : SimpleGraph V} {x : V} {β : ℝ} {a i j : ℕ}
    (p : StopAt G x β a i) (q : StopAt G x β a j) : i = j := by
  rcases lt_trichotomy i j with l|e|g
  · exact False.elim ((q.2 i l).not_ge p.1)
  · exact e
  · exact False.elim ((p.2 j g).not_ge q.1)

/-- Even a singleton prevents simultaneous literal real equality and integer output. -/
theorem integer_conflict (a t : ℕ) (h : StopAt (⊥ : SimpleGraph Unit) () (5/4) a t) :
    ¬ ∃ r : ℕ, (r:ℝ) = 2*((5/4:ℝ)*4^t) := by
  have s : StopAt (⊥ : SimpleGraph Unit) () (5/4) a 0 := by
    refine ⟨?_,by simp⟩
    exact (card_le_univ _).trans ((show Fintype.card Unit = 1 by decide).le.trans
      (Nat.mul_pos (by positivity) (card_pos.mpr ⟨(),center⟩)))
  rw [h.unique s]
  rintro ⟨r,eq⟩
  have n : 2*r = 5 := by exact_mod_cast (show 2*(r:ℝ) = 5 by rw [eq];norm_num)
  omega

theorem floor_scales {r : ℝ} (pos : 0 ≤ r) :
    2*⌊r⌋₊ ≤ ⌊2*r⌋₊ ∧ 2*⌊2*r⌋₊ ≤ ⌊4*r⌋₊ ∧ ⌊4*r⌋₊ ≤ 2*⌊2*r⌋₊+1 := by
  refine ⟨Nat.le_floor ?_,Nat.le_floor ?_,?_⟩
  · push_cast; linarith [Nat.floor_le pos]
  · push_cast; linarith [Nat.floor_le (show 0 ≤ 2*r by positivity)]
  suffices ⌊4*r⌋₊ < 2*⌊2*r⌋₊+2 by omega
  exact_mod_cast (show (⌊4*r⌋₊:ℝ) < 2*(⌊2*r⌋₊:ℝ)+2 from by
    linarith [Nat.lt_floor_add_one (2*r),Nat.floor_le (show 0 ≤ 4*r by positivity)])
end Better.Balls
