import RestorableShortestPaths.CoreWindowTrace

/-!
# Job identifiers and the one-fault participant count

The sender and receiver agree on a lexicographic encoding of the source
and one or two directed presentations of the failed edges. Only suffix
occurrences at participating sources can contribute to an outgoing queue.
-/

namespace RestorableShortestPaths.Distributed.Truncated

variable {n L B H f bits : Nat} {s x y : Fin n} {G : Graph (Fin n)}
  {w : Arc (Fin n) → Int} {ρ : Family (Fin n)} {e g : Arc (Fin n)}
  {net : Inputs n} {base : Cell n} {A : State n} {S : Finset (Fin n)}
  {p : Route (Fin n)}

def addresses₁ (n : Nat) := n*(n*n)
def addresses₂ (n : Nat) := n*((n*n)*(n*n))

def id₁ (n : Nat) : Fin n × Arc (Fin n) ≃ Fin (addresses₁ n) :=
  ((Equiv.refl _).prodCongr finProdFinEquiv).trans finProdFinEquiv

def id₂ (n : Nat) : Fin n × Arc (Fin n) × Arc (Fin n) ≃ Fin (addresses₂ n) :=
  ((Equiv.refl _).prodCongr ((finProdFinEquiv.prodCongr finProdFinEquiv).trans
    finProdFinEquiv)).trans finProdFinEquiv

def singles (A : State n) (net : Inputs n) (bits L B : Nat) : Jobs n bits (addresses₁ n) :=
  fun i => let z := (id₁ n).symm i
           single (row A z.1) net z.1 z.2 bits L B

def doubles (A : State n) (net : Inputs n) (bits L B : Nat) : Jobs n bits (addresses₂ n) :=
  fun i => let z := (id₂ n).symm i
           let D := lowerRows (row A z.1) net z.1 bits (stored L B) B
           search (two z.2.1 z.2.2) D net z.1 bits L B

@[simp] theorem singles_id :
    singles A net bits L B (id₁ n (s,e)) = single (row A s) net s e bits L B := by
  simp [singles]

@[simp] theorem doubles_id :
    doubles A net bits L B (id₂ n (s,e,g)) =
      search (two e g) (lowerRows (row A s) net s bits (stored L B) B) net s bits L B := by
  simp [doubles]

def names (L : Nat) (p : Route (Fin n)) :=
  (tail L p).toFinset ∪ (tail L p).toFinset.image Prod.swap

theorem mem_names : e ∈ names L p ↔ Window L p e := by
  rw [window_iff,not_avoids,names,Finset.mem_union,List.mem_toFinset,Finset.mem_image]
  refine or_congr_right ?_
  constructor
  · rintro ⟨b,hb,rfl⟩
    simpa using hb
  · intro hh
    exact ⟨e.swap,List.mem_toFinset.mpr hh,Prod.swap_swap _⟩

theorem names_size (L : Nat) (p : Route (Fin n)) : (names L p).card ≤ 2*L := by
  have hl := (List.toFinset_card_le (l := tail L p)).trans (tail_length L p)
  apply (Finset.card_union_le _ _).trans
  rw [Nat.two_mul]
  exact Nat.add_le_add hl (Finset.card_image_le.trans hl)

theorem ExactRows.participant (h : ExactRows G ρ w S A) (hg : Generated G w (ρ []))
    (hp : id₁ n (s,e) ∈ participants (singles A net bits L B) x) :
    s ∈ S ∧ Window (width L B) (ρ [] s x) e := by
  obtain ⟨d,hd⟩ := Option.isSome_iff_exists.mp (mem_present.mp hp)
  rw [singles_id] at hd
  have ha := offset_active hd
  have hx := List.all_eq_true.mp ha _ (one e).first_mem
  obtain ⟨_,hy⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨_,hv,_⟩ := Option.bind_eq_some_iff.mp hy
  obtain ⟨_,hb,_⟩ := Option.map_eq_some_iff.mp hv
  have hs := h.source hb
  exact ⟨hs,((h.base hs).accurate hg e L B).near
    (by unfold stored;omega) ha (one e).first_mem⟩

theorem ExactRows.single_count (h : ExactRows G ρ w S A) (hg : Generated G w (ρ []))
    (x : Fin n) : (participants (singles A net bits L B) x).card ≤ S.card*(2*width L B) := by
  let keys (s : Fin n) := (names (width L B) (ρ [] s x)).image (fun e => id₁ n (s,e))
  have hs : participants (singles A net bits L B) x ⊆ S.biUnion keys := by
    intro i hi
    obtain ⟨⟨s,e⟩,rfl⟩ := (id₁ n).surjective i
    obtain ⟨hm,hh⟩ := h.participant hg hi
    exact Finset.mem_biUnion.mpr ⟨s,hm,Finset.mem_image.mpr ⟨e,mem_names.mpr hh,rfl⟩⟩
  exact (Finset.card_le_card hs).trans (Finset.card_biUnion_le_card_mul S keys _
    (fun s _ => Finset.card_image_le.trans (names_size _ _)))

theorem row_nonempty {r : Record n} (h : lowerRows base net s bits H B x [e] = some r) :
    ∃ a, base x = some a := by
  rw [lowerRows] at h
  split at h
  · obtain ⟨_,ha,_⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨a,hb,_⟩ := report_iff.mp ha
    exact ⟨_,hb⟩
  · obtain ⟨_,ha,_⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_,ha⟩

end RestorableShortestPaths.Distributed.Truncated
