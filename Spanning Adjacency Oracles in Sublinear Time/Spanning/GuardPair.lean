import Spanning.GuardTests

namespace Spanning.Lower.Guard
open Finset
variable {E R : Type} [DecidableEq E] [Fintype E] [DecidableEq R] {d b p K : ℕ}

noncomputable def risk (G : Finset R) (A : R → Fin b → Finset E)
    (X : R → Finset (Fin b)) (d : ℕ) (i : R) (j : Fin b) (w : Fin (d*5) → E) :=
  spill (A i j) d w + if i ∈ G then trouble (A i) (X i) d j w else 0

theorem risk_bound (G : Finset R) (A : R → Fin b → Finset E) (X : R → Finset (Fin b))
    (mp : 0 < Fintype.card E) (dp : 0 < d)
    (small : ∀ i ∈ G, ∑ j, (A i j).card ≤ K) (few : ∀ i ∈ G, (X i).card ≤ p)
    (budget : 32*(p*Fintype.card E+d*5*K) ≤ b*Fintype.card E) (i : R) :
    16*(∑ j, ∑ w, risk G A X d i j w) ≤ b*M E (d*5) := by
  have a := sum_le_sum (s := univ) fun j _ => spill_bound (A i j) dp
  rw [← mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,Fintype.card_fin] at a
  by_cases g : i ∈ G
  · have t := trouble_bound (A i) (X i) mp (small i g) (few i g) budget
    simp only [risk,g,ite_true,sum_add_distrib]
    omega
  · simp only [risk,g,ite_false,Nat.add_zero]
    omega

open Classical in
noncomputable def errorBit (P : Prop) : ℕ := if P then 0 else 1

def certified (S : Finset E → Prop) (d : ℕ) (A : Finset E) :=
  S A ∧ d*A.card ≤ 2*Fintype.card E

theorem two_draws (G : Finset R) (A : R → Fin b → Finset E) (X : R → Finset (Fin b))
    (S : Fin b → Finset E → Prop)
    (mono : ∀ j u v, u ⊆ v → S j u → S j v)
    (span : ∀ i ∈ G, ∀ j ∉ X i, S j (A i j))
    (i r : R) (j : Fin b) (w : Fin (d*5) → E) :
    errorBit (certified (S j) d (screen (A i j) w ∪ screen (A r j) w)) ≤
      (if i ∉ G ∧ r ∉ G then 1 else 0) + risk G A X d i j w + risk G A X d r j w := by
  classical
  have step (u : R) (e : risk G A X d u j w = 0) :
      d*(screen (A u j) w).card ≤ Fintype.card E ∧ (u ∈ G → S j (screen (A u j) w)) := by
    unfold risk at e
    obtain ⟨z,f⟩ := Nat.add_eq_zero_iff.mp e
    have h : d*(screen (A u j) w).card ≤ Fintype.card E := by
      by_contra! a
      simp [spill,a] at z
    refine ⟨h,fun g => ?_⟩
    rw [ite_eq_left g] at f
    by_cases x : j ∈ X u
    · simp [trouble,x] at f
    by_cases good : ∀ a, w a ∉ A u j
    · simpa [screen,good] using span u g j x
    simp [trouble,discarded,good] at f
  unfold errorBit
  split
  · exact Nat.zero_le _
  rename_i fail
  by_contra! h
  obtain ⟨a,c⟩ := step i (by omega)
  obtain ⟨a',c'⟩ := step r (by omega)
  apply fail
  refine ⟨?_,?_⟩
  · by_cases g : i ∈ G
    · exact mono j _ _ subset_union_left (c g)
    have g' : r ∈ G := by
      by_contra v
      simp [g,v] at h
    exact mono j _ _ subset_union_right (c' g')
  · apply (Nat.mul_le_mul_left d (card_union_le ..)).trans
    rw [Nat.mul_add,two_mul]
    exact Nat.add_le_add a a'

theorem average_errors (C G : Finset R) (sub : G ⊆ C) (D : ℕ) (ok : 2*C.card ≤ 3*(G.card+D))
    (A : R → Fin b → Finset E) (X : R → Finset (Fin b))
    (S : Fin b → Finset E → Prop)
    (mono : ∀ j u v, u ⊆ v → S j u → S j v)
    (span : ∀ i ∈ G, ∀ j ∉ X i, S j (A i j))
    (mp : 0 < Fintype.card E) (dp : 0 < d)
    (small : ∀ i ∈ G, ∑ j, (A i j).card ≤ K) (few : ∀ i ∈ G, (X i).card ≤ p)
    (budget : 32*(p*Fintype.card E+d*5*K) ≤ b*Fintype.card E) :
    72*(∑ i ∈ C, ∑ r ∈ C, ∑ j, ∑ w : Fin (d*5) → E,
      errorBit (certified (S j) d (screen (A i j) w ∪ screen (A r j) w))) ≤
      (17*C.card*C.card+96*C.card*D)*(b*M E (d*5)) := by
  let Z := b*M E (d*5)
  have per (i r : R) :
      16*(∑ j, ∑ w : Fin (d*5) → E,
        errorBit (certified (S j) d (screen (A i j) w ∪ screen (A r j) w))) ≤
        2*Z + if i ∉ G ∧ r ∉ G then 16*Z else 0 := by
    have a := sum_le_sum (s := univ) (fun j _ =>
      sum_le_sum (s := (univ : Finset (Fin (d*5) → E))) (fun w _ => two_draws G A X S mono span i r j w))
    have u := risk_bound G A X mp dp small few budget
    have eq : (univ : Finset (Fin (d*5) → E)).card = M E (d*5) := by
      have h := tapes_card (univ : Finset E) (d*5)
      have t : tapes (univ : Finset E) (d*5) = univ := by
        ext w; simp [tapes]
      rw [t,card_univ (α := E)] at h
      exact h
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,eq,
      card_univ,Fintype.card_fin] at a
    unfold Z
    split
    · rename_i e
      rw [ite_eq_left e,mul_one] at a
      linarith only [a,u i,u r]
    · rename_i e
      rw [ite_eq_right e,mul_zero] at a
      linarith only [a,u i,u r]
  have cnt : (∑ i ∈ C, ∑ r ∈ C, if i ∉ G ∧ r ∉ G then 16*Z else 0) =
      (C \ G).card*(C \ G).card*(16*Z) := by
    have pair : ((C ×ˢ C).filter fun p => p.1 ∉ G ∧ p.2 ∉ G) = (C \ G) ×ˢ (C \ G) := by
      ext p
      simp only [mem_product,mem_filter,mem_sdiff]
      tauto
    have t := congrArg (fun F => ∑ _i ∈ F, 16*Z) pair
    rw [sum_filter,sum_product,sum_const,nsmul_eq_mul,Nat.cast_id,card_product] at t
    exact t
  have a := sum_le_sum (s := C) (fun i _ => sum_le_sum (s := C) (fun r _ => per i r))
  simp only [← mul_sum,sum_add_distrib] at a
  rw [cnt,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_id] at a
  let t := (C \ G).card
  have f : 3*t ≤ C.card+3*D := by unfold t;rw [card_sdiff_of_subset sub]; omega
  have g : 3*t+C.card ≤ 4*C.card := by unfold t;rw [card_sdiff_of_subset sub]; omega
  have bound : 9*t*t ≤ C.card*C.card+12*C.card*D := by
    linarith only [Nat.mul_le_mul_right (3*t+C.card) f,Nat.mul_le_mul_right (3*D) g]
  change _ ≤ (17*C.card*C.card+96*C.card*D)*Z
  unfold t at bound
  linarith only [a,Nat.mul_le_mul_right Z bound]

end Spanning.Lower.Guard
