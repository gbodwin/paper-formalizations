import OnlineReachabilityPreservers.WillowAshMasks

/-! Loss after repeated exclusions and a rooted pattern of scored nests. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Ash
open Finset Comparison HalfCrossing Crest Willow
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {src rows : Family n p} {i : Fin p} {x y z w : Fin n}
variable {h r M d : ℕ} {f : Score n p} {S : Finset (Cell n p)}
noncomputable def layers (src : Family n p) (W h : ℕ) (f : Score n p)
    (S : Finset (Cell n p)) : ℕ → Finset (Cell n p)
  | 0 => S
  | d+1 => step src W h f (layers src W h f S d)


theorem shrinking (src : Family n p) (W h : ℕ) (f : Score n p)
    (S : Finset (Cell n p)) : Antitone (layers src W h f S) := by
  apply antitone_nat_of_succ_le
  intro d
  rw [layers]
  exact filter_subset _ _


theorem surviving (s : Sound src) (ph : 0 < h) (hp : 0 < p) (long : p ≤ M)
    (cap : mass src ≤ M) (fail : ¬ RowBand.Flat n p 6 M (cost r h))
    (q : Window src (view src S) (M/p) f) (sub : S ⊆ pieceIncidences src univ)
    (pd : 0 < d) : r*(S \ layers src (M/p) h f S d).card < d*M := by
  let A := layers src (M/p) h f S
  have below (j) : A j ⊆ S := shrinking src (M/p) h f S (Nat.zero_le j)
  have dropOne (j) : r*(A j \ A (j+1)).card < M :=
    one s ph hp long cap fail (q.down s (below j)) ((below j).trans sub)
  have drop (j) : r*(S \ A (j+1)).card < r*(S \ A j).card + M := by
    have inc := shrinking src (M/p) h f S (show j ≤ j+1 by omega)
    have sum : (S \ A (j+1)).card = (S \ A j).card + (A j \ A (j+1)).card := by
      rw [card_sdiff_of_subset (below (j+1)),card_sdiff_of_subset (below j),
        card_sdiff_of_subset (show A (j+1) ⊆ A j from inc)]
      have := card_le_card (below j)
      have := card_le_card (show A (j+1) ⊆ A j from inc)
      omega
    rw [sum,mul_add]
    exact Nat.add_lt_add_left (dropOne j) _
  have bound (j) : r*(S \ A j).card ≤ j*M := by
    induction j with
    | zero => simp [A,layers]
    | succ j ih => rw [Nat.succ_mul]; exact (drop j).le.trans (Nat.add_le_add_right ih _)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pd.ne'
  rw [Nat.succ_mul]
  exact (drop j).trans_le (Nat.add_le_add_right (bound j) _)



/-- At stage j the parent of the new vertex j+1 is P j ≤ j. -/
def Tree (src : Family n p) (W : ℕ) (f : Score n p) (S : Finset (Cell n p))
    (i : Fin p) (z : Fin n) (d : ℕ) (P : ℕ → ℕ) (C : ℕ → Finset (Fin p)) :=
  ∃ g : ℕ → Fin n, g 0 = z ∧ (∀ j ≤ d, (i,g j) ∈ S) ∧
    (∀ j < d, ∀ k ≤ j, f i (g k) ≠ f i (g (j+1))) ∧
    ∀ j < d, ∃ T ⊆ omitRows S i (C j),
      (∀ k ≤ j, k ≠ P j → ∀ v ∈ T, v.2 ≠ g k) ∧
      Nest src (view src T) W f i (g (P j)) (g (j+1))

theorem avoidance {C : Finset (Fin p)} {A : Finset ℕ} {B : Finset (Fin n)}
    {v u : Cell n p} (hit : u ∈ allow (key f) S v (masks A B C)) :
    u ∈ omitRows S v.1 C ∧ (u.2 = v.2 ∨ u.2 ∉ B) := by
  obtain ⟨m,good⟩ := allowed.mp hit
  refine ⟨mem_filter.mpr ⟨m,?_⟩,?_⟩
  · rcases good 2 with same|off
    · exact .inl (by simpa [key] using same)
    exact .inr fun bad => off (by simpa [key,masks] using bad)
  rcases good 1 with same|off
  · exact .inl (by simpa [key] using same)
  exact .inr fun bad => off (by simpa [key,masks] using bad)

end OnlineReachabilityPreservers.Ash
