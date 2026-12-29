import PairFour.Finish
open Finset
namespace WA.Exec.Demand
open Nine (ends two_cuts)
variable {V : Type} [LinearOrder V] [Fintype V] {N : Network V} {P : Finset (V × V)}
    {C : Tape V} {ss : List (Stage V)} {q : ℕ}
local notation "n" => Fintype.card V

theorem batch_base {H : Ed V} {rs : List (Proposal V)} {o : Accepted V}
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
    base N P (seventh #P) ⊆ (phase N P bs).graph := by
  unfold phase
  dsimp only
  split
  · exact subset_union_left
  rename_i a h
  obtain ⟨_,_,_,_,_,e⟩ := first h
  exact batch_base e

def receipts (N : Network V) (P : Finset (V × V)) : List ((V × V) × Pair.Trail V) :=
  let d := seventh #P
  (demands (univ : Finset V)).filterMap fun p =>
    if p ∈ P then (Pair.route N (initial N (d^2)) p.1 p.2).map (fun r => (p,r)) else none

theorem receipt_iff {p : V × V} {r : Pair.Trail V} :
    (p,r) ∈ receipts N P ↔ p ∈ P ∧
      Pair.route N (initial N ((seventh #P)^2)) p.1 p.2 = some r := by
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
    base N s.pending (seventh #s.pending) ⊆ s.result.graph ∧ s.result.graph ⊆ join ss := by
  induction h with
  | done => simp at hs
  | @more P C a T rest pos eq _ _ _ _ ih =>
    rcases List.mem_cons.mp hs with rfl|m
    · subst a
      exact ⟨phase_base ..,subset_union_left⟩
    obtain ⟨b,i⟩ := ih m
    exact ⟨b,i.trans subset_union_right⟩

theorem Legal.paid (h : Legal N P C ss) (s : Stage V) (hs : s ∈ ss) (p : V × V) :
    let d := seventh #s.pending
    let F := initial N (d^2)
    let j := n/d^5
    let cutoff := d^4
    let D := (order N d p).edges
    ((∃ r, (p,r) ∈ receipts N s.pending) ↔ p ∈ s.pending ∧ Reach N.real p.1 p.2) ∧
    ∀ r, (p,r) ∈ receipts N s.pending →
      Path N.real F p.1 p.2 (dist N.real p.1 p.2) r.count r.edges r.nodes ∧
      (∀ L, Ready N.real F L p ↔ r.count ≤ L) ∧
      D ⊆ r.edges \ F ∧ #D = (if r.count ≤ j ∨ r.count*cutoff < n then min r.count (2*j) else 0) ∧ D ⊆ s.result.graph ∧ D ⊆ join ss ∧
      (if r.count ≤ j ∨ r.count*cutoff < n then (if r.count ≤ 2*j then D = r.edges \ F else D = (ends F p.1 p.2 r.edges j).edges) else D = ∅) := by
  intro d F j cutoff D
  constructor
  · constructor
    · rintro ⟨r,m⟩
      obtain ⟨a,e⟩ := receipt_iff.mp m
      have path := Pair.route_sound e
      exact ⟨a,_,path.use path.sub⟩
    rintro ⟨a,reach⟩
    cases e : Pair.route N F p.1 p.2 with
    | none => exact (Pair.absent e reach).elim
    | some r => exact ⟨r,receipt_iff.mpr ⟨a,e⟩⟩
  intro r m
  obtain ⟨mem,e⟩ := receipt_iff.mp m
  change Pair.route N F p.1 p.2 = some r at e
  obtain ⟨_,path,count,ready⟩ := Pair.route_spec e
  obtain ⟨b,sub⟩ := h.retained s hs
  have inc : D ⊆ s.result.graph :=
    ((subset_biUnion_of_mem (fun p => (order N d p).edges) mem).trans subset_union_right).trans b
  have eq : D = if r.count ≤ j ∨ r.count*cutoff < n then
      (if r.count ≤ 2*j then r.edges \ F else (ends F p.1 p.2 r.edges j).edges) else ∅ := by
    unfold D order
    dsimp only
    change Pair.route N (initial N (d^2)) p.1 p.2 = some r at e
    rw [e]
    dsimp only
    unfold cutoff j F
    split
    · split <;> rfl
    rfl
  refine ⟨path,ready,?_,?_,inc,inc.trans sub,?_⟩
  · rw [eq]
    split
    · split
      · exact Subset.rfl
      rename_i big
      obtain ⟨_,_,_,_,_,_,small⟩ := two_cuts path (tight_dist _ _ _) (Nat.lt_of_not_ge big)
      exact small
    exact empty_subset _
  · rw [eq]
    split
    · split
      · rename_i le
        exact count.trans (min_eq_left le).symm
      rename_i big
      obtain ⟨_,_,_,_,_,sz,_⟩ := two_cuts path (tight_dist _ _ _) (Nat.lt_of_not_ge big)
      exact sz.trans (min_eq_right (Nat.lt_of_not_ge big).le).symm
    rfl
  · rw [eq]
    split
    · split <;> rfl
    rfl

end WA.Exec.Demand
