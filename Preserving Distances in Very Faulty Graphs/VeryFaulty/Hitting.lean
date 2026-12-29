import VeryFaulty.Routes
import Mathlib.Data.Fintype.Option
namespace VeryFaulty.Source
open Finset

theorem bernoulli (n r k : ℕ) (hr : r ≤ n) :
    (n-r)^k * (n+k*r) ≤ n^k*n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have eq : n-r+r = n := Nat.sub_add_cancel hr
    have aux : (n-r)*(n+(k+1)*r) ≤ (n+k*r)*n := by
      calc
        _ = (n-r)*(n+k*r)+(n-r)*r := by ring
        _ ≤ (n-r)*(n+k*r)+(n+k*r)*r := Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
        _ = (n+k*r)*(n-r+r) := by ring
        _ = _ := by rw [eq]
    rw [pow_succ,pow_succ, Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ aux).trans (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ ih)

theorem miss (n r d k : ℕ) (hn : 0 < n) (hr : r ≤ n) (hd : n ≤ d*r) :
    2^k*(n-r)^(d*k) ≤ n^(d*k) := by
  have half : 2*(n-r)^d ≤ n^d := by
    apply (Nat.mul_le_mul_right_iff hn).mp
    rw [Nat.mul_comm 2,Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (by omega : 2*n ≤ n+d*r)).trans (bernoulli n r d hr)
  rw [pow_mul,pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left half k

variable {V A : Type} [Fintype V] [Fintype A] [DecidableEq V]

theorem hitting (R : A → Finset V) (r k : ℕ) (hr : 0 < r) (ha : Fintype.card A < 2^k)
    (hn : 0 < Fintype.card V) :
    ∃ S : Finset V, S.card ≤ (Fintype.card V/r+1)*k ∧
      ∀ a, r ≤ (R a).card → ∃ x ∈ S, x ∈ R a := by
  classical
  by_cases hk : k = 0
  · have hz : Fintype.card A = 0 := by simp [hk] at ha; omega
    have emp := Fintype.card_eq_zero_iff.mp hz
    exact ⟨∅,by simp,fun a => (emp.false a).elim⟩
  let n := Fintype.card V
  let d := n/r+1
  let p := d*k
  let bad := fun a => (univ : Finset (Fin p → V)).filter fun z =>
    r ≤ (R a).card ∧ ∀ j, z j ∉ R a
  have count (a) : (bad a).card ≤ (n-r)^p := by
    by_cases h : r ≤ (R a).card
    · let f := fun z : Fin p → ↥((R a)ᶜ) => fun i => (z i).val
      have sub : bad a ⊆ univ.image f := by
        intro z hz
        exact mem_image.mpr ⟨fun i => ⟨z i,mem_compl.mpr ((mem_filter.mp hz).2.2 i)⟩,
          mem_univ _,rfl⟩
      apply (card_le_card sub).trans
      apply card_image_le.trans
      rw [card_univ,Fintype.card_fun,Fintype.card_coe,card_compl,Fintype.card_fin]
      exact Nat.pow_le_pow_left (Nat.sub_le_sub_left h _) _
    · simp [bad,h]
  have lt : (univ.biUnion bad).card < Fintype.card (Fin p → V) := by
    rw [Fintype.card_fun,Fintype.card_fin]
    apply lt_of_le_of_lt (card_biUnion_le_card_mul _ _ _ (fun i _ => count i))
    rw [card_univ]
    by_cases h : 0 < (n-r)^p
    · apply lt_of_lt_of_le ((Nat.mul_lt_mul_right h).mpr ha)
      have hrn : r ≤ n := by
        by_contra! hh
        have hp : p ≠ 0 := Nat.mul_ne_zero (Nat.succ_ne_zero _) hk
        rw [Nat.sub_eq_zero_of_le hh.le,zero_pow hp] at h
        omega
      apply miss _ _ _ _ hn hrn
      unfold d
      rw [Nat.add_mul,one_mul,Nat.mul_comm (n/r)]
      have := Nat.div_add_mod n r
      have := Nat.mod_lt n hr
      omega
    · rw [Nat.eq_zero_of_not_pos h,Nat.mul_zero]
      exact Nat.pow_pos hn
  obtain ⟨z,_,hz⟩ := not_subset.mp (show ¬ univ ⊆ univ.biUnion bad from
    fun h => lt.not_ge (by simpa using card_le_card h))
  refine ⟨univ.image z,card_image_le.trans (by simp [p,d,n]),?_⟩
  intro a h
  by_contra! hall
  exact hz (mem_biUnion.mpr ⟨a,mem_univ _,mem_filter.mpr
    ⟨mem_univ _,h,fun j => hall (z j) (mem_image_of_mem z (mem_univ j))⟩⟩)

abbrev Scenario (V : Type) (f : ℕ) := V × (Fin f → Option (V × V))
def readFaults {f : ℕ} (a : Scenario V f) : Edges V :=
  univ.filter fun e => ∃ j, a.2 j = some e

theorem encode {f : ℕ} (s : V) (F : Edges V) (hc : F.card ≤ f) :
    ∃ a : Scenario V f, a.1 = s ∧ readFaults a = F := by
  classical
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥F ≤ Fintype.card (Fin f) from by simpa)
  let z := Function.extend u (fun e => some e.val) (fun _ => none)
  refine ⟨(s,z),rfl,?_⟩
  ext e
  simp only [readFaults,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨j,hj⟩
    by_cases h : ∃ i, u i = j
    · obtain ⟨i,rfl⟩ := h
      unfold z at hj
      rw [u.injective.extend_apply] at hj
      exact Option.some.inj hj ▸ i.property
    · unfold z at hj
      rw [Function.extend_apply' _ _ _ h] at hj
      contradiction
  · intro he
    exact ⟨u ⟨e,he⟩,u.injective.extend_apply _ _ _⟩

def logBudget (n f : ℕ) := (n.log2 + 1) * (2*f+1)
omit [DecidableEq V] in
theorem scenarios (V : Type) [Fintype V] (f : ℕ) :
    Fintype.card (Scenario V f) < 2^logBudget (Fintype.card V) f := by
  let n := Fintype.card V
  let b := 2^(n.log2+1)
  have h : n < b := Nat.lt_log2_self
  have h₂ : n*n+1 ≤ b^2 := by
    rw [pow_two]
    have := Nat.mul_le_mul h h
    rw [Nat.succ_mul,Nat.mul_succ] at this
    omega
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_option,Fintype.card_prod,Fintype.card_fin]
  unfold logBudget
  rw [pow_mul,pow_succ,pow_mul]
  change n*(n*n+1)^f < (b^2)^f*b
  rw [Nat.mul_comm _ b]
  exact Nat.mul_lt_mul_of_lt_of_le h (Nat.pow_le_pow_left h₂ f) (by positivity)
end VeryFaulty.Source
