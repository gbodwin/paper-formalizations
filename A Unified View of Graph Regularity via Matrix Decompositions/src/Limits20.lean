import Corollary20

noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Calibrated
open Pad
variable {V : Type} [Fintype V]

def prescribed (c q : ℕ) := (c*(q+1))^2

theorem accuracy_id (c q : ℕ) :
    (prescribed c q : ℝ) * (eps q)^2 = ((c:ℝ)/4096)^2 := by
  unfold prescribed eps
  push_cast
  field_simp

theorem exact_count (q : ℕ) :
    prescribed 4096 q = rounds (eps q) := by
  rw [rounds,← show (prescribed 4096 q : ℝ) = 1 / eps q ^ 2 by
    rw [eq_div_iff (by have := (calibrated q 0).1; positivity),accuracy_id]
    norm_num]
  exact (Nat.ceil_natCast _).symm

theorem obstruction {A : Mat V} {w : ℕ} (ha : Simple A) (ht : total A = 2*w)
    (hw : 0 < w) (q c : ℕ) :
    let G := pad A 1 (q*w)
    Simple G ∧ m G = edges q w ∧
    paper G (prescribed c q) (6*(2*c+2:ℝ)) ∧
    ∀ b U, near G b (eps q * m G) U → near A false (w/4096) (U ∘ inj 1 (q*w)) := by
  intro G
  have : Nonempty (X V 1 (q*w)) := ⟨left 0⟩
  have t := supplied ha ht q
  have hd : m G = edges q w := by unfold m G; rw [t.2.1]; ring
  refine ⟨t.1,hd,(prefix_iff _ _ _).mpr ?_,?_⟩
  · rw [hd]
    exact ⟨_,plant ha ht hw q c⟩
  · rw [hd]
    exact t.2.2.2.2.2.2.2

theorem once_per_square {A : Mat V} {w : ℕ} (ha : Simple A) (ht : total A = 2*w)
    (hw : 0 < w) (q : ℕ) :
    let G := pad A 1 (q*w)
    Simple G ∧ m G = edges q w ∧ paper G (rounds (eps q)) 49164 ∧
    ∀ b U, near G b (eps q * m G) U → near A false (w/4096) (U ∘ inj 1 (q*w)) := by
  have h := obstruction ha ht hw q 4096
  rw [exact_count] at h
  norm_num only [Nat.cast_ofNat,show (6*(2*4096+2):ℝ) = 49164 by norm_num] at h
  exact h

theorem recover {A : Mat V} {w : ℕ} (ht : total A = 2*w)
    (q : ℕ) {T : Finset (X V 1 (q*w))} {ok : ℕ → Prop}
    (allBalanced : ok (Fintype.card (X V 1 (q*w))/2))
    (sol : solves (pad A 1 (q*w)) (eps q) ok true T) :
    near A false (w/4096) ((fun i => decide (i ∈ T)) ∘ inj 1 (q*w)) := by
  let U := fun i => decide (i ∈ T)
  have e : eps q * m (pad A 1 (q*w)) = w/4096 := by
    rw [← (calibrated q w).2.2]
    congr 1
    unfold m edges
    rw [total_all,ht]
    push_cast
    ring
  refine ⟨by simp,fun S _ => ?_⟩
  have sz : ok (univ.filter (fun i => lift 1 (q*w) S i)).card := by
    have h := lift_bal 1 (q*w) S
    unfold bal at h
    rw [show (univ.filter (fun i => lift 1 (q*w) S i)).card =
      Fintype.card (X V 1 (q*w))/2 by omega]
    exact allBalanced
  have upperU := upper A (a:=1) (b:=q*w) U
  have z := sol.2 _ sz
  have ed : (univ.filter (fun i => U i)) = T := by ext; simp [U]
  simp only [Dynamic.signed,ite_true,← field_eq,e,lift_score] at z
  rw [field_eq _ U,ed] at upperU
  change _ ≤ field A (U ∘ inj 1 (q*w)) + _
  apply le_of_add_le_add_right (a := ((1:ℕ):ℝ) * ((q*w:ℕ):ℝ))
  exact z.trans ((add_le_add_left upperU _).trans_eq (add_right_comm _ _ _))

end GraphRegularity.Calibrated
