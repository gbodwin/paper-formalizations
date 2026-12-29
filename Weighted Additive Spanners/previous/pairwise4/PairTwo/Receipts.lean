import PairTwo.Finish
open Finset
namespace WA.Exec.Pair
variable {V : Type} [LinearOrder V] [Fintype V] {N : Network V} {P : Finset (V × V)}
    {C : Tape V} {ss : List (Stage V)} {q : ℕ}
local notation "n" => Fintype.card V

theorem batch_base {H : Ed V} {rs : List (Finset V)} {o : Accepted V}
    (e : batch N P q H rs = some o) : base N P q ⊆ o.graph := by
  induction rs generalizing H o with
  | nil => simp [batch] at e
  | cons R rs ih =>
    rw [batch] at e
    split at e
    · rename_i h
      cases e
      simp only [next,h.1,↓reduceIte]
      exact subset_union_left.trans subset_union_right
    obtain ⟨a,ha,eq⟩ := Option.map_eq_some_iff.mp e
    subst o
    exact ih (o := a) ha

theorem phase_base (N : Network V) (P : Finset (V × V)) (bs : Batches V) :
    base N P (Eight.cube #P) ⊆ (phase N P bs).graph := by
  unfold phase
  dsimp only
  split
  · exact subset_union_left
  rename_i a h
  obtain ⟨_,_,_,_,_,e⟩ := first h
  exact batch_base e

def receipts (N : Network V) (P : Finset (V × V)) : List ((V × V) × Trail V) :=
  let d := Eight.cube #P
  (demands (univ : Finset V)).filterMap fun p =>
    if p ∈ P then (buy N (initial N d) (n/d^2) p).map (fun r => (p,r)) else none

theorem receipt_iff {p : V × V} {r : Trail V} :
    (p,r) ∈ receipts N P ↔ p ∈ P ∧
      buy N (initial N (Eight.cube #P)) (n/(Eight.cube #P)^2) p = some r := by
  unfold receipts
  dsimp only
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨u,_,h⟩
    split at h
    · obtain ⟨_,e,eq⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨by assumption,e⟩
    contradiction
  rintro ⟨m,e⟩
  exact ⟨p,demands_iff.mpr (by simp),by simp [m,e]⟩

theorem Legal.retained (h : Legal N P C ss) (s : Stage V) (hs : s ∈ ss) :
    base N s.pending (Eight.cube #s.pending) ⊆ s.result.graph ∧ s.result.graph ⊆ join ss := by
  induction h with
  | done => simp at hs
  | @more P C a T rest pos eq _ _ _ _ ih =>
    rcases List.mem_cons.mp hs with rfl|m
    · subst a
      exact ⟨phase_base ..,subset_union_left⟩
    obtain ⟨b,i⟩ := ih m
    exact ⟨b,i.trans subset_union_right⟩

theorem Legal.paid (h : Legal N P C ss) (s : Stage V) (hs : s ∈ ss) (p : V × V) :
    let d := Eight.cube #s.pending
    let F := initial N d
    let L := n/d^2
    ((∃ r, (p,r) ∈ receipts N s.pending) ↔ p ∈ s.pending ∧ Ready N.real F L p) ∧
    ∀ r, (p,r) ∈ receipts N s.pending →
      Path N.real F p.1 p.2 (dist N.real p.1 p.2) r.count r.edges r.nodes ∧
      #(r.edges \ F) = r.count ∧ r.count ≤ L ∧ r.edges ⊆ s.result.graph ∧ r.edges ⊆ join ss := by
  intro d F L
  constructor
  · simp only [receipt_iff,← buy_iff,Option.isSome_iff_exists,exists_and_left]
    rfl
  intro r hr
  obtain ⟨mem,e⟩ := receipt_iff.mp hr
  obtain ⟨e',le⟩ := Option.filter_eq_some_iff.mp e
  obtain ⟨_,path,eq,_⟩ := route_spec e'
  obtain ⟨b,sub⟩ := h.retained s hs
  have ret : r.edges ⊆ s.result.graph := by
    have t : patch N F L p = r.edges := by unfold patch; rw [e]
    rw [← t]
    exact ((subset_biUnion_of_mem (patch N F L) mem).trans subset_union_right).trans b
  exact ⟨path,eq,of_decide_eq_true le,ret,ret.trans sub⟩

end WA.Exec.Pair
