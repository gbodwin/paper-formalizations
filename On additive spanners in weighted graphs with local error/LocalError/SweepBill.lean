import LocalError.CountSweep
namespace LocalError.TwoDP
open SimpleGraph Ordered DP Finset
variable {V B : Type} [LinearOrder B] [DecidableEq V] [Fintype V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {vs : List V} {t s : V}

omit [Fintype V] [DecidableRel G.Adj] in
theorem stop_short {p : G.Walk s t} (hm : p ∈ stop G s t) : p.length = 0 := by
  by_cases he : s = t
  · subst t
    rw [stop,dite_eq_left (rfl : s = s),List.mem_singleton] at hm
    subst p
    rfl
  simp [stop,he] at hm

omit [Fintype V] [DecidableRel G.Adj] in
theorem stop_count (G : SimpleGraph V) (s t : V) : (stop G s t).length ≤ 1 := by
  unfold stop
  split <;> simp

theorem extend_short (T : Cache G t) {h : ℕ}
    (hs : ∀ v p, fetch (v,0) T = some p → p.length ≤ h)
    {p : G.Walk s t} (hm : p ∈ options univ vs T s 0) : p.length ≤ h+1 := by
  rcases List.mem_append.mp hm with ha|ha
  · simp [stop_short ha]
  obtain ⟨v,_,he⟩ := List.mem_filterMap.mp ha
  unfold extend at he
  split at he
  · split at he
    · obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp he
      have he : fetch (v,0) T = some q := by
        have ec : (fun b => fetch (v,b) T) (0 - toll univ s v) = some q := hq
        rw [Nat.zero_sub] at ec
        exact ec
      simpa using hs v q he
    · contradiction
  · contradiction

theorem sweep_work (hv : ∀ v, v ∈ vs) (rank : (v : V) → G.Walk v t → B) (h : ℕ) :
    let T := TwoDP.sweep vs rank h
    (∀ v p, fetch (v,0) T.rows = some p → p.length ≤ h) ∧
    Bill.ok h (h * (vs.length * vs.length)) T.bill := by
  induction h with
  | zero =>
    constructor
    · intro v p hm
      simp only [TwoDP.sweep,rows_eq,fetch_tab (in_states hv v le_rfl)] at hm
      obtain ⟨a,b,he,_⟩ := (first_min _ _ hm).2
      exact (stop_short (p := p) (by rw [he];simp)).le
    · simpa only [Nat.zero_mul,Nat.mul_zero,TwoDP.sweep] using
        layer_ok vs rank (fun i => stop G i.1 t) 0 0 (fun i _ => stop_count G i.1 t)
          (fun _ _ _ hm => (stop_short hm).le)
  | succ h ih =>
    let T := TwoDP.sweep vs rank h
    let L := fun i : V × ℕ => options univ vs T.rows i.1 i.2
    have hl (i) (_ : i ∈ states vs 0) : (L i).length ≤ vs.length+1 := by
      unfold L options
      rw [List.length_append,Nat.add_comm]
      exact Nat.add_le_add (List.length_filterMap_le _ _) (stop_count ..)
    have hw (i) (hi : i ∈ states vs 0) (p) (hp : p ∈ L i) : p.length ≤ h+1 := by
      obtain ⟨s,b⟩ := i
      have he : b = 0 := by simpa using (List.mem_product.mp hi).2
      subst b
      exact extend_short T.rows ih.1 hp
    refine ⟨?_,?_⟩
    · intro s p hm
      simp only [TwoDP.sweep,rows_eq,fetch_tab (in_states hv s le_rfl)] at hm
      obtain ⟨a,b,he,_⟩ := (first_min _ _ hm).2
      exact extend_short T.rows ih.1 (vs := vs) (p := p) (by change p ∈ L (s,0); unfold L T; dsimp; rw [he];simp)
    have hp : Bill.ok (h+1) (h*(vs.length*vs.length)) T.bill :=
      ⟨ih.2.1,ih.2.2.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ h)))⟩
    rw [Nat.succ_mul]
    exact Bill.merge hp (layer_ok vs rank L _ _ hl hw)

end LocalError.TwoDP
