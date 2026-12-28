import RestorableShortestPaths.CoreProbe

/-!
# Detecting the size of the source set from a local row

After k pipeline rounds a processor tests D plus the number of sources
seen against k. Among the absent sources, the one with lowest true rank
would already have arrived if that test passed. Thus the test succeeds
at the same first time everywhere and the source list is then complete.
-/

namespace RestorableShortestPaths.Distributed.Discovery

open Local

variable {n bits k D : Nat} {G : Graph (Fin n)} {w : Arc (Fin n) → Int}
    {π : Scheme (Fin n)} {S : Finset (Fin n)} {s x : Fin n}
    {net : Inputs n} {r : Row n}

def seen (r : Row n) : Finset (Fin n) := Finset.univ.filter fun s => (r s).isSome

theorem seen_iff : s ∈ seen r ↔ ∃ a, r s = some a := by
  simp [seen,Option.isSome_iff_exists]

def done (D k : Nat) (r : Row n) : Bool := decide (D + (seen r).card ≤ k)

theorem seen_eq (hg : Generated G w π) (hc : Connected G) (hd : Diameter G D)
    (h : Current r (reference G w π S x) k) (he : done D k r = true) : seen r = S := by
  have hk := of_decide_eq_true he
  apply Finset.Subset.antisymm
  · intro s hs
    obtain ⟨a,ha⟩ := seen_iff.mp hs
    obtain ⟨b,hb,_⟩ := h.lower ha
    exact (reference_iff.mp hb).1
  by_contra hmiss
  obtain ⟨z,hz,hz'⟩ := Finset.not_subset.mp hmiss
  have hne : (S \ seen r).Nonempty := ⟨z,Finset.mem_sdiff.mpr ⟨hz,hz'⟩⟩
  obtain ⟨s,hs,hmin⟩ := Finset.exists_min_image _ (rank (reference G w π S x)) hne
  obtain ⟨hs₁,hs₂⟩ := Finset.mem_sdiff.mp hs
  have hr := reference_hit hs₁ (hc s x) w π
  have hsub : prior (reference G w π S x) s ⊆ seen r := by
    intro t ht
    by_contra ht'
    obtain ⟨a,ha,hle⟩ := (prior_iff hr).mp ht
    exact (rank_lt ha hr hle).not_ge (hmin _ (Finset.mem_sdiff.mpr ⟨(reference_iff.mp ha).1,ht'⟩))
  have hle : rank (reference G w π S x) s ≤ (seen r).card := Finset.card_le_card hsub
  obtain ⟨p,hp,hpl⟩ := hd _ _ (hc s x)
  have hl := ((hg.hit (hc s x)).shortest.min _ hp).trans hpl
  exact hs₂ (seen_iff.mpr ⟨_,h.ready hr ((Nat.add_le_add hl hle).trans hk)⟩)

theorem done_iff (hg : Generated G w π) (hi : Incoming G w net) (hf : Fits G w π bits)
    (hc : Connected G) (hd : Diameter G D) (S : Finset (Fin n)) (k : Nat) (x : Fin n) :
    done D k (live net bits S k x) = true ↔ D + S.card ≤ k := by
  rw [live_eq]
  have h := (valid_run hg hi hf S k).current hg x
  constructor
  · intro he
    have hk := of_decide_eq_true he
    rwa [seen_eq hg hc hd h he] at hk
  · intro hk
    apply decide_eq_true
    apply Nat.le_trans _ hk
    apply Nat.add_le_add_left
    apply Finset.card_le_card
    intro s hs
    obtain ⟨a,ha⟩ := seen_iff.mp hs
    obtain ⟨b,hb,_⟩ := h.lower ha
    exact (reference_iff.mp hb).1

def counted (net : Inputs n) (bits D : Nat) (S : Finset (Fin n)) (x : Fin n) :=
  (watch (fun k => done D k (live net bits S k x)) (D+n)).map
    (fun k => (k,seen (live net bits S k x)))

def Counted (net : Inputs n) (bits D : Nat) (S : Finset (Fin n)) : Prop :=
  ∀ x, counted net bits D S x = some (D+S.card,S)

theorem counted_all (hg : Generated G w π) (hi : Incoming G w net) (hf : Fits G w π bits)
    (hc : Connected G) (hd : Diameter G D) (S : Finset (Fin n)) :
    Counted net bits D S := by
  intro x
  have hk : D+S.card ≤ D+n := Nat.add_le_add_left (by simpa using S.card_le_univ) _
  have hh := (done_iff hg hi hf hc hd S (D+S.card) x).mpr (Nat.le_refl _)
  have he := watch_first (fun k => done D k (live net bits S k x)) hk hh
    (fun j hj he => hj.not_ge ((done_iff hg hi hf hc hd S j x).mp he))
  have h := (valid_run hg hi hf S (D+S.card)).current hg x
  rw [live_eq] at hh
  rw [counted,he,Option.map_some,live_eq,seen_eq hg hc hd h hh]

end RestorableShortestPaths.Distributed.Discovery
