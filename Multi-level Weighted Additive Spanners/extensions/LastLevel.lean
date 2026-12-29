import MLWAS
namespace MLWAS.Correction
open Finset
open scoped Classical
noncomputable section
variable {V : Type} {G : Graph V} {T : ℕ → Finset V} {L i : ℕ}
  {f R : ℕ → Edges V}

def height (T : ℕ → Finset V) (L : ℕ) :=
  ((range L).filter fun j => 1 < (T j).card).card

def minimum (T : ℕ → Finset V) (L : ℕ) :=
  if height T L = 0 then 0 else (T (height T L - 1)).card

theorem before (T : ℕ → Finset V) (L : ℕ) : height T L ≤ L :=
  (card_filter_le ..).trans (card_range _).le

theorem kept (h : Antitone T) : i < height T L ↔ i < L ∧ 1 < (T i).card := by
  let A := (range L).filter fun j => 1 < (T j).card
  constructor
  · intro hi
    refine ⟨hi.trans_le (before ..),?_⟩
    by_contra! small
    have s : A ⊆ range i := by
      intro j hj
      apply mem_range.mpr
      by_contra! w
      exact (mem_filter.mp hj).2.not_ge ((card_le_card (h w)).trans small)
    exact hi.not_ge ((card_le_card s).trans (card_range _).le)
  rintro ⟨l,p⟩
  have s : range (i+1) ⊆ A := by
    intro j hj
    have ij := Nat.le_of_lt_succ (mem_range.mp hj)
    exact mem_filter.mpr ⟨mem_range.mpr (ij.trans_lt l),p.trans_le (card_le_card (h ij))⟩
  exact (card_range _).symm.le.trans (card_le_card s)

theorem last (h : Antitone T) (p : 0 < height T L) :
    1 < minimum T L ∧ minimum T L = (T (height T L - 1)).card ∧
    ∀ i < L, 1 < (T i).card → minimum T L ≤ (T i).card := by
  simp only [minimum,ite_eq_right p.ne']
  refine ⟨((kept h).mp (show height T L - 1 < height T L by omega)).2,trivial,?_⟩
  intro i hi si
  have := (kept h).mpr ⟨hi,si⟩
  exact card_le_card (h (by omega))

theorem final_set (h : Antitone T) (p : 0 < L) (b : 1 < (T (L-1)).card) :
    height T L = L ∧ minimum T L = (T (L-1)).card := by
  have s : L - 1 < height T L := (kept h).mpr ⟨by omega,b⟩
  have a := before T L
  have e : height T L = L := by omega
  exact ⟨e,by simp [minimum,e,p.ne']⟩

theorem tiny {S : Finset V} (s : S.card ≤ 1) : Spans G ∅ (2*G.W) S := by
  refine ⟨empty_subset _,?_⟩
  intro x a y b
  obtain rfl := card_le_one.mp s _ a _ b
  exact Covers.self

def install (T : ℕ → Finset V) (L : ℕ) (f : ℕ → Edges V) (i : ℕ) :=
  if i < height T L then rounding (height T L) f i else ∅

theorem zero_tail (h : Antitone T) (_hi : i < L) (s : (T i).card ≤ 1) :
    install T L f i = ∅ := by simp [install,kept h,s.not_gt]

theorem empty (h : Antitone T) (e : ∀ i < L, (T i).card ≤ 1) :
    height T L = 0 ∧ minimum T L = 0 ∧ (∀ i, install T L f i = ∅) ∧
    cost L (install T L f) = 0 := by
  have z : height T L = 0 := by
    by_contra! ne
    obtain ⟨a,b⟩ := (kept h).mp (Nat.pos_of_ne_zero ne)
    exact b.not_ge (e _ a)
  simp [minimum,install,z,cost]

theorem restore (h : Antitone T)
    (ok : Feasible (network G (2*G.W) T h) (height T L) (rounding (height T L) f)) :
    Feasible (network G (2*G.W) T h) L (install T L f) ∧
    cost L (install T L f) = cost (height T L) (rounding (height T L) f) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i hi
    unfold install
    split
    next w => exact ok.1 i w
    next w => exact tiny (le_of_not_gt fun s => w ((kept h).mpr ⟨hi,s⟩))
  · intro i j ij _
    unfold install
    by_cases hj : j < height T L
    · rw [ite_eq_left hj,ite_eq_left (ij.trans_lt hj)]
      exact ok.2 i j ij hj
    rw [ite_eq_right hj]
    exact empty_subset _
  · unfold cost
    rw [← sum_subset (range_mono (before T L)) (f:=fun i => (install T L f i).card)]
    · exact sum_congr rfl fun i hi => by simp [install,mem_range.mp hi]
    intro i _ hi
    simp [install,mt mem_range.mpr hi]

end
end MLWAS.Correction
