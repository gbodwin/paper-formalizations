import OnlineReachabilityPreservers.WillowPack

/-! Combine the rows and extract equal positive lengths. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Willow
open Finset Comparison HalfCrossing Crest
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {src rows : Family n p} {i : Fin p} {x y z : Fin n}

open scoped Sigma.Lex
variable {M r : ℕ}

def charge (r : ℕ) := (r*20) * Crest.loss 5 (3*(r*20))

theorem capacity (src : Family n p) (hp : 0 < p) (long : p ≤ M) (cap : mass src ≤ M) :
    let W := M/p
    let J := Σₗ i : Fin p, Slot src W i
    Fintype.card J ≤ 5*p ∧ Fintype.card J * W ≤ 3*M := by
  intro W J
  have pw : 0 < W := Nat.div_pos long hp
  have room : Fintype.card J * W ≤ 3*M := by
    simp only [J,Slot,Fintype.card_lex,Fintype.card_sigma,Fintype.card_fin,
      sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one,add_mul,sum_mul]
    have h := sum_le_sum (s := univ) fun i _ =>
      show 2*((src i).length/W)*W ≤ 2*(src i).length from
        (mul_assoc ..).le.trans (Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..))
    rw [← mul_sum] at h
    have v : p*W ≤ M := Nat.mul_div_le M p
    unfold mass at cap
    omega
  have slots : ∑ i, (src i).length/W ≤ 2*p := by
    apply Nat.le_of_mul_le_mul_right _ pw
    rw [sum_mul]
    have h : M < p*(W+1) := Nat.lt_mul_div_succ M hp
    have sm : p ≤ p*W := Nat.le_mul_of_pos_right _ pw
    rw [mul_add,mul_one] at h
    exact (sum_le_sum (fun i _ => Nat.div_mul_le_self (src i).length W)).trans
      (cap.trans (by rw [mul_assoc];omega))
  refine ⟨?_,room⟩
  simp only [J,Slot,Fintype.card_lex,Fintype.card_sigma,Fintype.card_fin,
    sum_add_distrib,← mul_sum,sum_const,card_univ,smul_eq_mul,mul_one]
  omega

theorem flat (nd : ∀ i, (src i).Nodup) (sub : ∀ i, (rows i).Sublist (src i))
    (s : Sound rows) (hp : 0 < p) (long : p ≤ M) (cap : mass src ≤ M)
    (low : M ≤ r * mass rows) (none : ∀ i z, z ∈ rows i → ¬ Fork src rows (M/p) i z) :
    RowBand.Flat n p 6 M (charge r) := by
  let W := M/p
  choose parts below disj width pay sep using fun i =>
    pack s (nd i) (sub i) (Nat.div_pos long hp) (none i)
  let J := Σₗ i : Fin p, Slot src W i
  let parent (j : J) := j.fst
  let pieces (j : J) := parts j.fst j.snd
  have mono : Monotone parent := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    rcases Sigma.Lex.le_def.mp h with lt | ⟨eq,_⟩
    · exact lt.le
    exact eq.le
  have good : HalfBridgeFree (Before pieces) 6 := by
    refine legal parent mono
      (fun {j _ _} h => listBefore_of_sublist (paths := fun j => rows (parent j)) (cut := pieces)
        (s.1 _) (below j.fst j.snd) h) ?_ s.2.1 s.2.2.1 ?_
    · rintro ⟨i,a⟩ ⟨j,b⟩ x ne eq
      change i = j at eq
      subst j
      exact disj i (j := a) (k := b) (x := x) (fun e => ne (by subst b; rfl))
    rintro ⟨i,a⟩ ⟨j,b⟩ x y z w ne eq
    change i = j at eq
    subst j
    exact @sep i a b x y z w (fun e => ne (by subst b;rfl)) rfl
  have total : (∑ j, (pieces j).length) = ∑ i, ∑ j, (parts i j).length := by
    rw [Fintype.sum_equiv (ofLex : J ≃ (Σ i : Fin p, Slot src W i))
      (fun j => (pieces j).length) (fun j => (parts j.fst j.snd).length) (fun _ => rfl),
      Fintype.sum_sigma]
  have cover : M ≤ r*20*∑ j, (pieces j).length := by
    rw [total,mul_assoc]
    refine low.trans (Nat.mul_le_mul_left _ ?_)
    rw [mul_sum]
    exact sum_le_sum fun i _ => pay i
  have pos := hp.trans_le long
  obtain ⟨slots,room⟩ := capacity src hp long cap
  exact Crest.flat pieces (fun j => (below j.fst j.snd).nodup (s.1 _)) good pos
    (Nat.mul_pos (by decide : 0 < 3) (Nat.pos_of_mul_pos_right (pos.trans_le cover)))
    slots (room.trans ((Nat.mul_le_mul_left 3 cover).trans_eq (mul_assoc ..).symm))
    (fun j => width j.fst j.snd) cover

end OnlineReachabilityPreservers.Willow
