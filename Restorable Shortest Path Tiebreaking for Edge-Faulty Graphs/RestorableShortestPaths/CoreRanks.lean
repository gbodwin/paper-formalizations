import RestorableShortestPaths.CoreWordSingle

/-!
# Local source ranks and exact broadcast times

A vertex orders known sources by increasing hop distance, breaking ties by
source identifier. Its proposed send time is distance plus zero-based rank.
This module proves that the local rule agrees with the complete-information
schedule. The subtle direction is exclusion of premature broadcasts. If a
source earlier than a tentative entry is missing, choose such a source of
least true rank. Every earlier true source is already represented before
the tentative entry, so the missing source's own deadline has arrived.
-/

namespace RestorableShortestPaths.Distributed

structure Label (n : Nat) where
  hops : Nat
  weight : Int
  parent : Option (Fin n)
  deriving Repr, DecidableEq

abbrev Row (n : Nat) := Fin n → Option (Label n)
abbrev State (n : Nat) := Fin n → Row n

variable {n k : Nat} {s t u : Fin n} {a b c : Label n} {r q : Row n}

def Before (a : Label n) (s : Fin n) (b : Label n) (t : Fin n) : Prop :=
  a.hops < b.hops ∨ (a.hops = b.hops ∧ s < t)

instance (a : Label n) (s : Fin n) (b : Label n) (t : Fin n) :
    Decidable (Before a s b t) := by unfold Before; infer_instance

theorem Before.trans (h : Before a s b t) (h' : Before b t c u) : Before a s c u := by
  unfold Before at *
  omega

theorem Before.mono {a' b' : Label n} (h : Before a s b t)
    (hl : a'.hops ≤ a.hops) (hr : b.hops ≤ b'.hops) : Before a' s b' t := by
  unfold Before at *
  omega

def precedes (r : Row n) (s t : Fin n) : Bool :=
  match r s, r t with
  | some a, some b => decide (Before a s b t)
  | _, _ => false

def prior (r : Row n) (s : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun t => precedes r t s)

def rank (r : Row n) (s : Fin n) : Nat := (prior r s).card

def slot (r : Row n) (s : Fin n) (a : Label n) := a.hops + rank r s

theorem prior_iff (ha : r s = some a) :
    t ∈ prior r s ↔ ∃ b, r t = some b ∧ Before b t a s := by
  cases ht : r t <;> simp [prior,precedes,ha,ht]

theorem self_absent (ha : r s = some a) : s ∉ prior r s := by
  rw [prior_iff ha]
  simp [ha,Before]

theorem rank_lt (ha : r s = some a) (hb : r t = some b) (h : Before a s b t) :
    rank r s < rank r t := by
  have hsub : prior r s ⊆ prior r t := by
    intro u hu
    obtain ⟨c,hc,hca⟩ := (prior_iff ha).mp hu
    exact (prior_iff hb).mpr ⟨_,hc,hca.trans h⟩
  exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr
    ⟨s,(prior_iff hb).mpr ⟨_,ha,h⟩,self_absent ha⟩)

theorem slot_lt (ha : r s = some a) (hb : r t = some b) (h : Before a s b t) :
    slot r s a < slot r t b := by
  have hl := rank_lt ha hb h
  unfold slot
  unfold Before at h
  omega

theorem slot_unique (ha : r s = some a) (hb : r t = some b)
    (h : slot r s a = slot r t b) : s = t := by
  by_contra hne
  have hcomp : Before a s b t ∨ Before b t a s := by unfold Before; omega
  rcases hcomp with hl | hr
  · exact (slot_lt ha hb hl).ne h
  · exact (slot_lt hb ha hr).ne h.symm

/-- The first row is locally known, the second is the reference row. -/
structure Current (r q : Row n) (k : Nat) : Prop where
  lower : ∀ {s b}, r s = some b → ∃ a, q s = some a ∧ a.hops ≤ b.hops
  ready : ∀ {s a}, q s = some a → slot q s a ≤ k → r s = some a

theorem Current.subset (h : Current r q k) (ha : q s = some a) (hb : r s = some b)
    (hab : a.hops ≤ b.hops) (hk : slot r s b ≤ k) : prior q s ⊆ prior r s := by
  by_contra hnot
  obtain ⟨z,hz,hz'⟩ := Finset.not_subset.mp hnot
  have hne : (prior q s \ prior r s).Nonempty := ⟨z,Finset.mem_sdiff.mpr ⟨hz,hz'⟩⟩
  obtain ⟨t,ht,hmin⟩ := Finset.exists_min_image _ (rank q) hne
  obtain ⟨ht₁,ht₂⟩ := Finset.mem_sdiff.mp ht
  obtain ⟨c,hc,hca⟩ := (prior_iff ha).mp ht₁
  have hsub : prior q t ⊆ prior r s := by
    intro u hu
    by_contra hmiss
    obtain ⟨d,hd,hdc⟩ := (prior_iff hc).mp hu
    have hm : u ∈ prior q s := (prior_iff ha).mpr ⟨_,hd,hdc.trans hca⟩
    exact (rank_lt hd hc hdc).not_ge (hmin _ (Finset.mem_sdiff.mpr ⟨hm,hmiss⟩))
  have hrt : rank q t ≤ rank r s := Finset.card_le_card hsub
  have htk : slot q t c ≤ k := by
    unfold slot at hk ⊢
    unfold Before at hca
    omega
  exact ht₂ ((prior_iff hb).mpr ⟨c,h.ready hc htk,hca.mono (Nat.le_refl _) hab⟩)

theorem Current.rank_eq (h : Current r q k) (ha : q s = some a) (hk : slot q s a ≤ k) :
    rank r s = rank q s := by
  have hra := h.ready ha hk
  have he : prior r s = prior q s := by
    ext t
    constructor
    · intro ht
      obtain ⟨b,hb,hba⟩ := (prior_iff hra).mp ht
      obtain ⟨c,hc,hl⟩ := h.lower hb
      exact (prior_iff ha).mpr ⟨c,hc,hba.mono hl (Nat.le_refl _)⟩
    · intro ht
      obtain ⟨b,hb,hba⟩ := (prior_iff ha).mp ht
      exact (prior_iff hra).mpr ⟨b,h.ready hb ((slot_lt hb ha hba).le.trans hk),hba⟩
  exact congrArg Finset.card he

theorem Current.agree (h : Current r q k) :
    (r s = some a ∧ slot r s a = k) ↔ q s = some a ∧ slot q s a = k := by
  constructor
  · rintro ⟨hr,hs⟩
    obtain ⟨b,hb,hl⟩ := h.lower hr
    have hle : rank q s ≤ rank r s := Finset.card_le_card (h.subset hb hr hl hs.le)
    have hk : slot q s b ≤ k := by unfold slot at hs ⊢; omega
    have he := Option.some.inj (hr.symm.trans (h.ready hb hk))
    subst a
    rw [slot,h.rank_eq hb hk] at hs
    exact ⟨hb,hs⟩
  · rintro ⟨ha,hk⟩
    exact ⟨h.ready ha hk.le,by rw [slot,h.rank_eq ha hk.le]; exact hk⟩

end RestorableShortestPaths.Distributed
