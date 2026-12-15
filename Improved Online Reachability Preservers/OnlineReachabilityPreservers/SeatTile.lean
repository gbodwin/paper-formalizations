import OnlineReachabilityPreservers.RiverOverlap

/-! Disjoint pairs and rings give lower bounds on the number of lost positions.
The relation is allowed to be partial. An isolated position costs nothing. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Seat
open Finset
variable {I : Type*} [DecidableEq I] {r : I → I → Prop} {s c u : Finset I}

def Single (r : I → I → Prop) (s : Finset I) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, r i j → r i k → j = k

def Free (r : I → I → Prop) (s : Finset I) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, ¬ r i j

def Closed (r : I → I → Prop) (c : Finset I) : Prop :=
  c.Nonempty ∧ ∀ j ∈ c, ∃ i ∈ c, r i j

def Ring (r : I → I → Prop) (c : Finset I) : Prop :=
  Closed r c ∧ ∀ t ⊂ c, ¬Closed r t

def Tile (r : I → I → Prop) (c : Finset I) : Prop :=
  (∃ i j, i ≠ j ∧ r i j ∧ c = {i,j}) ∨ Ring r c

/-- Each step removes a tile, so the charged pairs and rings are disjoint.
A ring of odd size pays the rounded-up half. -/
inductive Pack (r : I → I → Prop) : Finset I → ℕ → Prop where
  | stop (s : Finset I) : Pack r s 0
  | step {s c : Finset I} {k : ℕ} : c ⊆ s → Tile r c → Pack r (s \ c) k → Pack r s ((c.card+1)/2 + k)

omit [DecidableEq I] in
theorem Single.mono (f : Single r s) (sub : c ⊆ s) : Single r c :=
  fun i hi j hj k hk => f i (sub hi) j (sub hj) k (sub hk)

omit [DecidableEq I] in
theorem Free.mono (f : Free r s) (sub : c ⊆ s) : Free r c :=
  fun i hi j hj => f i (sub hi) j (sub hj)

theorem Closed.perm (h : Closed r c) (f : Single r c) :
    ∃ p : I → I, Set.InjOn p c ∧ c.image p = c ∧ ∀ i ∈ c, r (p i) i := by
  classical
  have ex (j : I) : ∃ i, j ∈ c → i ∈ c ∧ r i j := by
    by_cases hj : j ∈ c
    · obtain ⟨i,hi,e⟩ := h.2 j hj
      exact ⟨i,fun _ => ⟨hi,e⟩⟩
    · exact ⟨j,fun m => (hj m).elim⟩
  choose p spec using ex
  have inj : Set.InjOn p c := by
    intro i hi j hj eq
    have t := spec i hi
    rw [eq] at t
    exact f _ t.1 i hi j hj t.2 (spec j hj).2
  have sub : c.image p ⊆ c := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (spec j hj).1
  exact ⟨p,inj,eq_of_subset_of_card_le sub (card_image_of_injOn inj).ge,
    fun j hj => (spec j hj).2⟩

theorem Tile.loss (tile : Tile r c) (f : Single r c)
    (sub : u ⊆ c) (ok : Free r u) : 2*u.card ≤ c.card := by
  classical
  rcases tile with ⟨i,j,ne,edge,rfl⟩|ring
  · have less : u ⊂ ({i,j} : Finset I) :=
      ⟨sub,fun h => ok i (h (by simp)) j (h (by simp)) edge⟩
    have b := card_lt_card less
    simp [ne] at b ⊢
    omega
  obtain ⟨p,inj,image,edge⟩ := ring.1.perm f
  have apart : Disjoint u (u.image p) := by
    apply disjoint_left.mpr
    intro i hi m
    obtain ⟨j,hj,rfl⟩ := mem_image.mp m
    exact ok _ hi j hj (edge j (sub hj))
  have part : u.image p ⊆ c := by
    have b : u.image p ⊆ c.image p := image_subset_image sub
    rwa [image] at b
  have b := card_le_card (union_subset sub part)
  rw [card_union_of_disjoint apart,card_image_of_injOn (inj.mono (show (u : Set I) ⊆ c from sub))] at b
  omega

end OnlineReachabilityPreservers.Seat
