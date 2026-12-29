import EpicFail.PolyReview
import EpicFail.Counterexample

namespace EpicFail.Pairs
variable {V : Type*} [DecidableEq V] {H : Edges V} {r : Sym2 V → ℕ} {k : ℕ}

abbrev Family (V : Type*) := Finset (Sym2 (Sym2 V))

/-- Definition 5 using unordered pairs of distinct edges. -/
def Unordered (H : Edges V) (r : Sym2 V → ℕ) (k : ℕ) (U : Family V) :=
  (∀ e a, s(e,a) ∈ U → e ∈ H ∧ a ∈ H ∧ e ≠ a) ∧
  ∀ C ⊆ H, Cycle C → ∀ e, Last C r e →
    (C.card ≤ 2*k → ∃ a ∈ C, s(e,a) ∈ U) ∧
    (C.card ≤ k+1 → ∃ a ∈ C, ∃ b ∈ C, s(e,a) ≠ s(e,b) ∧ s(e,a) ∈ U ∧ s(e,b) ∈ U)

def orient (H : Edges V) (r : Sym2 V → ℕ) (U : Family V) :=
  (H ×ˢ H).filter fun p => r p.2 < r p.1 ∧ s(p.1,p.2) ∈ U

def forget (B : Blocks V) := B.image fun p => s(p.1,p.2)

variable {U : Family V} {B : Blocks V}

theorem orient_valid (hu : Unordered H r k U) : Double H r k (orient H r U) := by
  constructor
  · intro p hp
    obtain ⟨h,lt,_⟩ := Finset.mem_filter.mp hp
    obtain ⟨h1,h2⟩ := Finset.mem_product.mp h
    exact ⟨h1,Finset.mem_filter.mpr ⟨h2,lt⟩⟩
  intro C sub cy e last
  have hit : ∀ a ∈ C, s(e,a) ∈ U → (e,a) ∈ orient H r U := by
    intro a ha h
    have ne := (hu.1 _ _ h).2.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨sub last.1,sub ha⟩,
      last.2 a (Finset.mem_erase.mpr ⟨ne.symm,ha⟩),h⟩
  obtain ⟨long,short⟩ := hu.2 _ sub cy e last
  constructor
  · intro le
    obtain ⟨a,ha,pa⟩ := long le
    exact ⟨a,ha,hit a ha pa⟩
  · intro le
    obtain ⟨a,ha,b,hb,ne,pa,pb⟩ := short le
    exact ⟨a,ha,b,hb,fun eq => ne (by rw [eq]),hit a ha pa,hit b hb pb⟩

theorem forget_valid (hd : Double H r k B) : Unordered H r k (forget B) := by
  constructor
  · intro e a ha
    obtain ⟨⟨x,y⟩,hp,eq⟩ := Finset.mem_image.mp ha
    obtain ⟨hx,hy⟩ := hd.1 _ hp
    obtain ⟨hy,lt⟩ := Finset.mem_filter.mp hy
    have ne : x ≠ y := fun h => lt.ne (congrArg r h.symm)
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨hx,hy,ne⟩
    · exact ⟨hy,hx,ne.symm⟩
  intro C sub cy e last
  have hit : ∀ a, (e,a) ∈ B → s(e,a) ∈ forget B := fun a h =>
    Finset.mem_image.mpr ⟨(e,a),h,rfl⟩
  obtain ⟨long,short⟩ := hd.2 _ sub cy e last
  constructor
  · intro le
    obtain ⟨a,ha,pa⟩ := long le
    exact ⟨a,ha,hit a pa⟩
  · intro le
    obtain ⟨a,ha,b,hb,ne,pa,pb⟩ := short le
    refine ⟨a,ha,b,hb,?_,hit a pa,hit b pb⟩
    intro eq
    rcases Sym2.eq_iff.mp eq with h|h
    · exact ne h.2
    · exact ne (h.2.trans h.1)

theorem orient_size (H : Edges V) (r : Sym2 V → ℕ) (U : Family V) :
    (orient H r U).card ≤ U.card := by
  refine Finset.card_le_card_of_injOn (fun p => s(p.1,p.2))
    (fun _ hp => (Finset.mem_filter.mp hp).2.2) ?_
  intro p hp q hq eq
  have lt := (Finset.mem_filter.mp hp).2.1
  have gt := (Finset.mem_filter.mp hq).2.1
  rcases Sym2.eq_iff.mp eq with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact Prod.ext h1 h2
  · rw [h1,h2] at lt; exact (lt.not_ge gt.le).elim

theorem equivalence (H : Edges V) (r : Sym2 V → ℕ) (k cap : ℕ) :
    (∃ U, Unordered H r k U ∧ U.card ≤ cap) ↔
    (∃ B, Double H r k B ∧ B.card ≤ cap) := by
  constructor
  · rintro ⟨U,h,le⟩
    exact ⟨_,orient_valid h,(orient_size H r U).trans le⟩
  · rintro ⟨B,h,le⟩
    exact ⟨_,forget_valid h,Finset.card_image_le.trans le⟩

theorem failure :
    ∃ L : List (Sym2 Fan.V), L.Nodup ∧ Sorted L Fan.w ∧ L.toFinset = Fan.E ∧
      let J := run (Need false Fan.E Fan.w 2 5) L
      J = Fan.E ∧ EFT Fan.E J Fan.w 2 5 ∧
        ¬ ∃ U, Unordered J (rank L) 3 U ∧ U.card ≤ 2*J.card := by
  obtain ⟨L,hn,hs,hl,eq,eft,no⟩ := Fan.literal_counterexample
  exact ⟨L,hn,hs,hl,eq,eft,fun h => no ((equivalence _ _ _ _).mp h)⟩

end EpicFail.Pairs
