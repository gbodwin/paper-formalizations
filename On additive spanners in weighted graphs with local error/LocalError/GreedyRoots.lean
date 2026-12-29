import LocalError.Ordered
namespace LocalError.Ordered
open Finset
variable {V I : Type} [DecidableEq V]

def heavy (A : I → Finset V) (P : Finset I) (d p : ℕ) (v : V) :=
  decide (p < d * (P.filter fun z => v ∈ A z).card)

def roots (vs : List V) (A : I → Finset V) (d p : ℕ) :
    ℕ → Finset I → Finset V × Finset I
  | 0,P => (∅,P)
  | k+1,P =>
    match vs.find? (heavy A P d p) with
    | none => (∅,P)
    | some v =>
      let res := roots vs A d p k (P.filter (fun z => v ∉ A z))
      (insert v res.1,res.2)

theorem first_heavy {vs : List V} {A : I → Finset V} {P : Finset I} {d p : ℕ} {v : V}
    (h : vs.find? (heavy A P d p) = some v) :
    p < d * (P.filter fun z => v ∈ A z).card ∧
    ∃ l r, vs = l ++ v :: r ∧ ∀ u ∈ l, d * (P.filter fun z => u ∈ A z).card ≤ p := by
  obtain ⟨hv,l,r,he,hl⟩ := List.find?_eq_some_iff_append.mp h
  exact ⟨of_decide_eq_true hv,l,r,he,fun u hu => by simpa [heavy] using hl u hu⟩

theorem roots_aux {vs : List V} (hv : ∀ v, v ∈ vs)
    (A : I → Finset V) (P : Finset I) (d p k : ℕ) (fuel : d * P.card ≤ k * p) :
    let (R,Q) := roots vs A d p k P
    R.card ≤ k ∧ Q ⊆ P ∧
      (∀ z ∈ P, z ∉ Q → ∃ v ∈ R, v ∈ A z) ∧
      ∀ v, d * (Q.filter fun z => v ∈ A z).card ≤ p := by
  induction k generalizing P with
  | zero =>
    refine ⟨by simp,Subset.rfl,by simp,fun v => ?_⟩
    exact (Nat.mul_le_mul_left d (card_filter_le _ _)).trans
      (fuel.trans (by simp))
  | succ k ih =>
    rw [roots]
    cases h : vs.find? (heavy A P d p) with
    | none =>
      refine ⟨by simp,Subset.rfl,by simp,fun v => ?_⟩
      simpa [heavy] using List.find?_eq_none.mp h v (hv v)
    | some v =>
      have hhit := (first_heavy h).1
      let S := P.filter (fun z => v ∉ A z)
      have f : d * S.card ≤ k * p := by
        have e := card_filter_add_card_filter_not (s := P) (fun z => v ∈ A z)
        rw [← e,Nat.mul_add,Nat.succ_mul] at fuel
        unfold S
        omega
      obtain ⟨hr,hq,hc,hb⟩ := ih S f
      refine ⟨(card_insert_le _ _).trans (Nat.succ_le_succ hr),
        hq.trans (filter_subset _ _),?_,hb⟩
      intro z hz hne
      by_cases hx : v ∈ A z
      · exact ⟨v,mem_insert_self _ _,hx⟩
      obtain ⟨u,hu,ha⟩ := hc z (mem_filter.mpr ⟨hz,hx⟩) hne
      exact ⟨u,mem_insert_of_mem hu,ha⟩

theorem cover_spec [Fintype V] {vs : List V} (hv : ∀ v, v ∈ vs)
    (A : I → Finset V) (P : Finset I) (d : ℕ) :
    let (R,Q) := roots vs A d P.card d P
    R.card ≤ d ∧ Q ⊆ P ∧ (∀ z ∈ P, z ∉ Q → ∃ v ∈ R, v ∈ A z) ∧
      d * (∑ z ∈ Q, (A z).card) ≤ Fintype.card V * P.card := by
  let Q := (roots vs A d P.card d P).2
  obtain ⟨hr,hq,hc,hb⟩ := roots_aux hv A P d P.card d le_rfl
  refine ⟨hr,hq,hc,?_⟩
  have h := sum_le_sum (s := univ) (fun v _ => hb v)
  rw [← mul_sum] at h
  have eq : (∑ v, (Q.filter fun z => v ∈ A z).card) = ∑ z ∈ Q, (A z).card := by
    simp_rw [card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro z _
    rw [← card_filter]
    simp
  rw [eq] at h
  simpa using h
end LocalError.Ordered
