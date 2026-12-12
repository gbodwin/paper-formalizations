import OnlineReachabilityPreservers.ComparisonDescent

/-! The minimal pair has no cheap loss of occupied slots. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p k C : ℕ} {rows : Family n p}

/-- Incidence sets include their actual supports, without isolated slots. -/
def Expansion {n p : ℕ} (C : ℕ) (rows : Family n p) : Prop :=
  ∀ S ⊆ pieceIncidences rows univ,
    (S.image Prod.snd).card + (S.image Prod.fst).card < n+p →
    ∀ t : ℕ, t*(S.image Prod.snd).card ≤ n → t*(S.image Prod.fst).card ≤ p →
      t*S.card + C*((n-t*(S.image Prod.snd).card) + (p-t*(S.image Prod.fst).card)) < mass rows

theorem StrictDrop.expansion (drop : StrictDrop n p k C (mass rows))
    (ss : ∀ i, (rows i).Nodup) (legal : HalfBridgeFree (Before rows) k)
    (high : C*(n+p) < mass rows) : Expansion C rows := by
  intro S sub less t vn qp
  rcases eq_empty_or_nonempty S with rfl|ne
  · simpa using high
  obtain ⟨part,nd,ok,total⟩ := power_restrict_incidences (half := true) (k := k) rows ss legal S sub
  have lower := drop (card_pos.mpr (ne.image Prod.snd)) (card_pos.mpr (ne.image Prod.fst))
    less vn qp part nd ok
  unfold mass at lower
  rwa [total] at lower

private theorem fiber {d : ℕ} (f : Fin p × Fin n → Fin d)
    (miss : ∀ S : Finset (Fin p × Fin n), (S.image f).card < d →
      (S.image Prod.snd).card + (S.image Prod.fst).card < n+p)
    (ss : ∀ i, (rows i).Nodup) (grow : Expansion C rows) (a : Fin d) :
    C < projectionFiberCard (pieceIncidences rows univ) f a := by
  let E := pieceIncidences rows univ
  let S := E.filter (fun e => ¬ f e = a)
  have missing : a ∉ S.image f := by
    rintro h
    obtain ⟨e,on,eq⟩ := mem_image.mp h
    exact (mem_filter.mp on).2 eq
  have small : (S.image f).card < d := by
    simpa using card_lt_card (show S.image f ⊂ univ from
      ⟨subset_univ _,fun h => missing (h (mem_univ _))⟩)
  have vn : (S.image Prod.snd).card ≤ n := by simpa using card_le_univ (S.image Prod.snd)
  have qp : (S.image Prod.fst).card ≤ p := by simpa using card_le_univ (S.image Prod.fst)
  have lt := miss S small
  have strict := grow S (filter_subset _ _) lt 1 (by simpa using vn) (by simpa using qp)
  simp only [one_mul] at strict
  have large : C ≤ C*((n-(S.image Prod.snd).card)+(p-(S.image Prod.fst).card)) :=
    Nat.le_mul_of_pos_right C (by omega)
  have total : projectionFiberCard E f a + S.card = mass rows :=
    (card_filter_add_card_filter_not (s := E) (fun e => f e = a)).trans
      (pieceIncidences_card ss univ)
  change C < projectionFiberCard E f a
  omega

theorem Expansion.length (grow : Expansion C rows) (ss : ∀ i, (rows i).Nodup)
    (i : Fin p) : C < (rows i).length := by
  rw [← List.toFinset_card_of_nodup (ss i),← projectionFiberCard_row]
  refine fiber Prod.fst ?_ ss grow i
  intro S short
  have : (S.image Prod.snd).card ≤ n := by simpa using card_le_univ (S.image Prod.snd)
  omega

theorem Expansion.degree (grow : Expansion C rows) (ss : ∀ i, (rows i).Nodup)
    (x : Fin n) : C < (occurrences (fun i => (rows i).toFinset) x).card := by
  rw [← projectionFiberCard_vertex]
  refine fiber Prod.snd ?_ ss grow x
  intro S short
  have : (S.image Prod.fst).card ≤ p := by simpa using card_le_univ (S.image Prod.fst)
  omega

end OnlineReachabilityPreservers.Comparison
