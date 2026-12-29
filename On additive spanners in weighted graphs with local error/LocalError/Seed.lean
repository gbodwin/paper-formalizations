import LocalError.Ordered
namespace LocalError.Ordered
open SimpleGraph Finset Network
variable {V : Type} [DecidableEq V]

def low (vs : List V) (w : V → ℚ) : ℕ → Finset V → Finset V
  | 0,_ => ∅
  | d+1,S =>
    match chooseMin w (vs.filter fun i => decide (i ∈ S)) with
    | none => ∅
    | some v => insert v (low vs w d (S.erase v))

theorem low_spec {vs : List V} (hv : ∀ v, v ∈ vs) (w : V → ℚ) (S : Finset V) (k : ℕ) :
    let A := low vs w k S
    A ⊆ S ∧ A.card ≤ k ∧ ∀ v ∈ S, v ∉ A → k ≤ A.card ∧ ∀ u ∈ A, w u ≤ w v := by
  induction k generalizing S with
  | zero => simp [low]
  | succ k ih =>
    rw [low]
    cases h : chooseMin w (vs.filter fun i => decide (i ∈ S)) with
    | none =>
      have hn (i : V) (hi : i ∈ S) : False := by
        have hm : i ∈ vs.filter (fun i => decide (i ∈ S)) := by simp [hv,hi]
        rw [(empty_iff ..).mp h] at hm
        contradiction
      exact ⟨empty_subset _,by simp,fun i hi => (hn i hi).elim⟩
    | some v =>
      obtain ⟨hm,l,r,he,_⟩ := first_min _ _ h
      have hx : v ∈ S := by
        have hi : v ∈ vs.filter (fun i => decide (i ∈ S)) := by rw [he];simp
        exact of_decide_eq_true (List.mem_filter.mp hi).2
      let A := low vs w k (S.erase v)
      obtain ⟨hA,hn,hlo⟩ := ih (S.erase v)
      have hva : v ∉ A := fun ha => (mem_erase.mp (hA ha)).1 rfl
      change insert v A ⊆ S ∧ _
      refine ⟨insert_subset hx (hA.trans (erase_subset _ _)),?_,?_⟩
      · rw [card_insert_of_notMem hva]
        exact Nat.succ_le_succ hn
      intro b hb hba
      rw [mem_insert,not_or] at hba
      obtain ⟨hc,hw⟩ := hlo b (mem_erase.mpr ⟨hba.1,hb⟩) hba.2
      refine ⟨?_,?_⟩
      · rw [card_insert_of_notMem hva]
        exact Nat.succ_le_succ hc
      intro u hu
      rcases mem_insert.mp hu with rfl|hu
      · exact hm _ (by simp [hv,hb])
      exact hw _ hu

variable [Fintype V]

def incident (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ)
    (d : ℕ) (s : V) :=
  low vs (fun t => w s(s,t)) d (univ.filter (G.Adj s))

def seed (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ) (d : ℕ) :=
  univ.biUnion fun s => (incident G vs w d s).image (fun t => s(s,t))

theorem seed_spec {N : Network V} [DecidableRel N.G.Adj] {vs : List V} {w : Sym2 V → ℚ}
    (hv : ∀ v, v ∈ vs) (hw : ∀ e, (w e : ℝ) = N.w e) (d : ℕ) :
    let H := seed N.G vs w d
    N.Valid H ∧ H.card ≤ Fintype.card V * d ∧ N.Light d H := by
  let A := incident N.G vs w d
  have ha (s : V) := low_spec hv (fun t => w s(s,t)) (univ.filter (N.G.Adj s)) d
  have hsub (s : V) := (ha s).1
  have hcard (s : V) := (ha s).2.1
  have hle (s : V) := (ha s).2.2
  let F := fun s => (A s).image (fun t => s(s,t))
  let H := univ.biUnion F
  have inc (s t : V) (ht : t ∈ A s) : s(s,t) ∈ H :=
    mem_biUnion.mpr ⟨s,mem_univ _,mem_image_of_mem _ ht⟩
  refine ⟨?_,?_,?_⟩
  · intro e he
    obtain ⟨s,_,h⟩ := mem_biUnion.mp he
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h
    exact N.G.mem_edgeSet.mpr (mem_filter.mp (hsub s ht)).2
  · apply card_biUnion_le.trans
    have h (s : V) : (F s).card ≤ d := card_image_le.trans (hcard s)
    simpa using sum_le_sum (s := univ) (fun s _ => h s)
  intro s t a he
  obtain ⟨hc,hm⟩ := hle s t (mem_filter.mpr ⟨mem_univ _,a⟩) (fun h => he (inc s t h))
  refine ⟨A s,hc,fun x hx => ⟨(mem_filter.mp (hsub s hx)).2,inc s x hx,?_⟩⟩
  rw [← hw,← hw]
  exact_mod_cast hm x hx
end LocalError.Ordered
