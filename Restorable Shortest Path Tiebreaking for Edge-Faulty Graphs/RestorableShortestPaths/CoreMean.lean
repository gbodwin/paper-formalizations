import RestorableShortestPaths.CoreDeficiency

/-!
# Unconditional expected edge count

Even a failed trial is charged its entire output. A graph has at most
n² edges, so a failure probability at most n^(-c-1) contributes at most n
to the expectation. Each inequality is exact in the uniform tape space.
-/

namespace RestorableShortestPaths.Distributed.Additive

open Truncated Sample Local
open scoped Classical

variable {n b c f K A B : Nat} {G : Graph (Fin n)} {P : Neighbors n}
    {C : Finset (Fin n)} {E : Finset (Arc (Fin n))}
    {α : Type} [Fintype α] {U : α → Prop} {X : α → Nat}

def assembled (P : Neighbors n) (C : Finset (Fin n)) (f : Nat) (E : Finset (Arc (Fin n))) :=
  (graphOf E).join (graphOf (arcs P C f))

def Expected (b c f K : Nat) (H : α → Graph (Fin n)) : Prop :=
  (∑ z, (edges (H z)).card)^(b+1) ≤
    (budget b c f K * 2^(b+1))^(b+1) * n^(2*(b+1)-1) * (Fintype.card α)^(b+1)

theorem charge_all (hu : Usually n (c+1) U)
    (H : α → Graph (Fin n)) (h : ∀ z, U z → (edges (H z)).card ≤ A + X z)
    (hx : ∑ z, X z ≤ B * Fintype.card α) :
    (∑ z, (edges (H z)).card) ≤ (A+B+n)*Fintype.card α := by
  let bad := Finset.univ.filter (fun z => ¬ U z)
  have hh : bad.card * n ≤ Fintype.card α :=
    (Nat.mul_le_mul_left _ (Nat.le_self_pow (Nat.succ_ne_zero _) n)).trans hu
  have hl : (∑ z : α, if ¬ U z then n*n else 0) ≤ n*Fintype.card α := by
    calc
      _ = bad.card*(n*n) := by
        rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul]
      _ = n*(bad.card*n) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hh
  calc
    _ ≤ ∑ z, (A + X z + if ¬ U z then n*n else 0) := by
      apply Finset.sum_le_sum
      intro z _
      by_cases hz : U z
      · exact (h z hz).trans (Nat.le_add_right ..)
      · rw [ite_eq_left hz]
        exact (universal_edges _).trans (Nat.le_add_left ..)
    _ ≤ Fintype.card α*A + B*Fintype.card α + n*Fintype.card α := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,
        Finset.card_univ]
      exact Nat.add_le_add (Nat.add_le_add_left hx _) hl
    _ = _ := by ring

theorem successful_cost (hn : 2 ≤ n) (hp : Input G P) (hb : 0 < b)
    (hc : C.card ≤ quota n b c)
    (he : Result G C f (quota n b c) b K E) :
    (edges (assembled P C f E)).card ≤
      (factor b c K + coeff b c) * (scale n b)^b * n + extraCost G C f := by
  apply (Cluster.join_card _ _).trans
  have hm := preserver_edges hn hb he.2
  have ha := ((graphOf_count _).trans (attach_charge hp C f)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left n (hc.trans (quota_sharp hn hb c))) _)
  exact (Nat.add_le_add hm ha).trans (le_of_eq (by ring))

theorem expected (hn : 2 ≤ n) (hp : Input G P) (hb : 0 < b)
    (E : Coin n b × α → Finset (Arc (Fin n)))
    (hu : Usually n (c+1) (fun z : Coin n b × α =>
      (centers z.1).card ≤ quota n b c ∧ Result G (centers z.1) f (quota n b c) b K (E z))) :
    Expected b c f K (fun z => assembled P (centers z.1) f (E z)) := by
  have h := charge_all hu (fun z => assembled P (centers z.1) f (E z))
    (fun _ hz => successful_cost hn hp hb hz.1 hz.2) (avg_other (α := α) G hn b f)
  let r := scale n b
  let L := Fintype.card (Coin n b × α)
  have h₁ : n ≤ r^b*n := Nat.le_mul_of_pos_left _ (Nat.pow_pos (scale_pos hn b))
  have h₂ : (factor b c K + coeff b c) * r^b * n + 2*(f+1)^2*r^b*n + n ≤
      budget b c f K*r^b*n := by
    apply (Nat.add_le_add_left h₁ _).trans
    exact le_of_eq (by unfold budget;ring)
  have h₃ := h.trans (Nat.mul_le_mul_right L h₂)
  have h₄ : budget b c f K * r^b*n*L =
      (budget b c f K * L) * units 1 (b+1) (scale n b) * n := by
    rw [units,Nat.add_sub_cancel,Nat.one_mul]
    unfold r
    ring
  rw [h₄] at h₃
  apply ((scaled hn b).edges h₃).trans
  rw [Nat.mul_one,Nat.mul_right_comm (budget b c f K) L,Nat.mul_pow _ L]
  exact le_of_eq (by unfold L;ring)

end RestorableShortestPaths.Distributed.Additive
