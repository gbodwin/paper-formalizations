import DirectedFlowCutGap.PotentialBandCut

/-! Each vertex changes its band at most once among the permitted shifts.
At most one representative per vertex, plus zero, preserves all cuts. -/
namespace DirectedFlowCutGap.PotentialBandCut

variable {n period : Nat}

def breakpoint (period coordinate : Nat) : Nat := period-(coordinate%period)

def breaks (potential : Fin n → Nat) (period : Nat) : Finset Nat :=
  insert 0 ((Finset.univ.image (breakpoint period ∘ potential)).filter (· < period))

theorem breaks_card (potential : Fin n → Nat) (period : Nat) :
    (breaks potential period).card ≤ n+1 := by
  have filtered := Finset.card_filter_le (s := Finset.univ.image (breakpoint period ∘ potential))
    (p := (· < period))
  have image := Finset.card_image_le (s := (Finset.univ : Finset (Fin n)))
    (f := breakpoint period ∘ potential)
  have initial := Finset.card_insert_le 0
    ((Finset.univ.image (breakpoint period ∘ potential)).filter (· < period))
  simp only [Finset.card_univ,Fintype.card_fin] at image
  unfold breaks
  omega

theorem break_lt {potential : Fin n → Nat} (positive : 0 < period) {r : Nat}
    (member : r ∈ breaks potential period) : r < period := by
  rcases Finset.mem_insert.mp member with rfl | inside
  · exact positive
  · exact (Finset.mem_filter.mp inside).2

private theorem below_nonempty (potential : Fin n → Nat) (period shift : Nat) :
    ((breaks potential period).filter (· ≤ shift)).Nonempty :=
  ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_insert_self ..,Nat.zero_le _⟩⟩

def representative (potential : Fin n → Nat) (period shift : Nat) : Nat :=
  ((breaks potential period).filter (· ≤ shift)).max' (below_nonempty potential period shift)

theorem representative_spec (potential : Fin n → Nat) (period shift : Nat) :
    representative potential period shift ∈ breaks potential period ∧
      representative potential period shift ≤ shift :=
  Finset.mem_filter.mp (Finset.max'_mem ..)

theorem below_representative {potential : Fin n → Nat} {period shift r : Nat}
    (listed : r ∈ breaks potential period) (inside : r ≤ shift) :
    r ≤ representative potential period shift :=
  Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨listed,inside⟩)

theorem band_by_break {period shift coordinate : Nat} (positive : 0 < period) (inRange : shift < period) :
    band period shift coordinate =
      coordinate/period + if breakpoint period coordinate ≤ shift then 1 else 0 := by
  unfold band breakpoint
  rw [Nat.add_div positive,Nat.div_eq_of_lt inRange,Nat.mod_eq_of_lt inRange,Nat.add_zero]
  have same : period ≤ coordinate%period+shift ↔ period-(coordinate%period) ≤ shift := by omega
  simp only [same]

theorem band_representative (potential : Fin n → Nat) (positive : 0 < period)
    {shift : Nat} (inRange : shift < period) (v : Fin n) :
    band period (representative potential period shift) (potential v) =
      band period shift (potential v) := by
  let a := representative potential period shift
  have observed := representative_spec potential period shift
  rw [band_by_break positive (observed.2.trans_lt inRange),band_by_break positive inRange]
  have agree : breakpoint period (potential v) ≤ a ↔ breakpoint period (potential v) ≤ shift := by
    constructor
    · exact fun below => below.trans observed.2
    · intro below
      have listed : breakpoint period (potential v) ∈ breaks potential period :=
        Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨v,Finset.mem_univ v,rfl⟩,below.trans_lt inRange⟩)
      exact below_representative listed below
  dsimp only [a] at agree
  simp only [agree]

theorem cut_representative (A : Vector (Vector Bool n) n) (potential : Fin n → Nat)
    (positive : 0 < period) {shift : Nat} (inRange : shift < period) :
    cut A potential period (representative potential period shift) = cut A potential period shift := by
  ext e
  simp only [cut,Finset.mem_filter,band_representative potential positive inRange]

def frequency (potential : Fin n → Nat) (period start : Nat) : Nat :=
  ((Finset.range period).filter (fun shift => representative potential period shift = start)).card

theorem frequency_total (potential : Fin n → Nat) (period : Nat) :
    (∑ a ∈ breaks potential period, frequency potential period a) = period := by
  have into : Set.MapsTo (representative potential period) (Finset.range period) (breaks potential period) :=
    fun shift _ => (representative_spec potential period shift).1
  simpa only [frequency,Finset.card_range] using (Finset.card_eq_sum_card_fiberwise into).symm

theorem frequency_cut (A : Vector (Vector Bool n) n) (potential : Fin n → Nat)
    (positive : 0 < period) (u v : Fin n) :
    (∑ a ∈ (breaks potential period).filter (fun k => (u,v) ∈ cut A potential period k),
        frequency potential period a) =
      ((Finset.range period).filter (fun k => (u,v) ∈ cut A potential period k)).card := by
  classical
  unfold frequency
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  congr 1
  ext shift
  constructor
  · intro accepted
    have ⟨small,allowed⟩ := Finset.mem_filter.mp accepted
    have inside := (Finset.mem_filter.mp allowed).2
    exact Finset.mem_filter.mpr ⟨small,cut_representative A potential positive
      (Finset.mem_range.mp small) ▸ inside⟩
  · intro accepted
    have ⟨small,allowed⟩ := Finset.mem_filter.mp accepted
    exact Finset.mem_filter.mpr ⟨small,Finset.mem_filter.mpr
      ⟨(representative_spec potential period shift).1,
        (cut_representative A potential positive (Finset.mem_range.mp small)).symm ▸ allowed⟩⟩

end DirectedFlowCutGap.PotentialBandCut
