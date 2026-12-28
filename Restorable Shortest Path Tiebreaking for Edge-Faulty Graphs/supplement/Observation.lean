import RestorableShortestPaths.Refinement27

namespace IndependentObservation
open RestorableShortestPaths AppendixTree Comb

/-- Only positive integral widths, with each square root exact. -/
def Exact : List ℕ → Prop
  | [] => True
  | [d] => 1 ≤ d
  | d :: e :: ds => d = e^2 ∧ Exact (e :: ds)

theorem parameters : ∀ ds, Exact ds → ∃ t : ℕ, 1 ≤ t ∧ ds = widths t ds.length
  | [], _ => ⟨1,le_rfl,rfl⟩
  | [d], h => ⟨d,h,by simp [widths]⟩
  | d::e::ds, h => by
    obtain ⟨hd,hr⟩ := h
    obtain ⟨t,ht,he⟩ := parameters (e::ds) hr
    have htop : e = t^(2^ds.length) := (List.cons.inj (by
      simpa only [List.length_cons,widths] using he :
        e::ds = t^(2^ds.length)::widths t ds.length)).1
    refine ⟨t,ht,?_⟩
    rw [List.length_cons,widths]
    exact congrArg₂ List.cons (by rw [hd,htop,List.length_cons,pow_succ 2,pow_mul]) he

/-- The physical finite graph, for every exact width chain of positive length. -/
theorem part_c (d : ℕ) (ds : List ℕ) (h : Exact (d::ds)) :
    Fintype.card (Vertex (d::ds)) ≤ 2 * (ds.length + 1) * d^2 := by
  obtain ⟨t,ht,he⟩ := parameters _ h
  have top : d = t^(2^ds.length) := (List.cons.inj (by
    simpa only [List.length_cons,widths] using he :
      d::ds = t^(2^ds.length)::widths t ds.length)).1
  have bound := widths_vertices ht (ds.length+1)
  rw [pow_succ 2 ds.length,pow_mul,←top] at bound
  rw [Fintype.card_coe,Comb.count,he,List.length_cons]
  exact bound.trans (Nat.mul_le_mul_right _ (by omega))

/-- Direct specialization without a lower bound of two on the last width. -/
theorem power_c {t : ℕ} (ht : 1 ≤ t) (f : ℕ) :
    let d := t^(2^f)
    Fintype.card (Vertex (widths t (f+1))) ≤ (f+2)*d^2 ∧
    (f+2)*d^2 ≤ 2*(f+1)*d^2 := by
  intro d
  have bound := widths_vertices ht (f+1)
  rw [pow_succ 2 f,pow_mul] at bound
  rw [Fintype.card_coe,Comb.count]
  exact ⟨bound,Nat.mul_le_mul_right _ (by omega)⟩

/-- The induction on p. 24, using only the two upper bounds. -/
theorem printed_induction : ∀ (d : ℕ) (ds : List ℕ), Exact (d::ds) →
    (nodes (d::ds)).card ≤ 2*(ds.length+1)*d^2
  | d, [], h => by
    have hd : 1 ≤ d := h
    apply (nodes_bound d []).trans
    simp only [List.length_nil,nodes,Finset.card_singleton]
    nlinarith
  | d, e::ds, h => by
    obtain ⟨hd,hr⟩ := h
    have ih := printed_induction e ds hr
    rw [← hd] at ih
    apply ((nodes_bound d _).trans (Nat.add_le_add_left (Nat.mul_le_mul_left d ih) _)).trans
    rw [List.length_cons]
    nlinarith [Nat.zero_le (d*d)]

#print axioms printed_induction
#print axioms part_c
#print axioms power_c
end IndependentObservation
