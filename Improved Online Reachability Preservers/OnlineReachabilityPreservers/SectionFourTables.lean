import OnlineReachabilityPreservers.AssignmentFiniteLevels

/-! Stop preprocessing at the first doubling covering the finite pair
population. Later requests keep using this table, even with repeats. -/
namespace OnlineReachabilityPreservers.SectionFour
open Finset
variable {V : Type*} [LinearOrder V] {b K : ℕ}

def level (b K i : ℕ) := indexLevel b (min i (K-1))
def last (b K : ℕ) := indexLevel b (K-1)

theorem stored (hb : 0 < b) (K i : ℕ) : level b K i ≤ last b K :=
  indexLevel_mono hb (min_le_right ..)

theorem reused (b : ℕ) {i : ℕ} (after : K-1 ≤ i) : level b K i = last b K := by
  rw [level,min_eq_right after]; rfl

theorem firstCover (hb : 0 < b) (hK : 0 < K) :
    K ≤ dyadicQuota b (last b K) ∧
      ∀ j < last b K, dyadicQuota b j < K := by
  have h := indexLevel_covers hb (K-1)
  rw [Nat.sub_add_cancel hK] at h
  refine ⟨h,?_⟩
  intro j small
  exact lt_of_not_ge fun high => small.not_ge
    (indexLevel_le_of_cover (i := K-1) hb (by omega))

omit [LinearOrder V] in
theorem population [Fintype V] (Q : Arcs V) : Q.card ≤ Fintype.card V ^ 2 := by
  simpa [Fintype.card_prod,pow_two] using card_le_univ Q

variable (choose : PathRule V) (Q : Arcs V) (F : ℕ → ℕ)

def reply (b K i : ℕ) (d : V × V) :=
  indexSensitivePath choose Q b F (min i (K-1)) d

def output (b K : ℕ) (D : List (V × V)) : Arcs V :=
  univ.biUnion fun i : Fin D.length => pathArcs (reply choose Q F b K i (D.get i))

theorem valid (G : Arcs V) (b K i : ℕ) {d : V × V} (hd : d ∈ Q)
    (rule : ∀ A ⊆ G, ∀ e ∈ Q, pathArcs (choose A e) ⊆ G ∧
      (∀ path, choose A e = some path → Walk G e.1 e.2 path) ∧
      (Reach G e.1 e.2 → ∃ path, choose A e = some path)) :
    (∀ path, reply choose Q F b K i d = some path → Walk G d.1 d.2 path) ∧
      (Reach G d.1 d.2 → ∃ path, reply choose Q F b K i d = some path) :=
  indexSensitivePath_valid choose G Q b F _ d hd rule

theorem same (b : ℕ) (D : List (V × V)) (fit : D.length ≤ K) :
    output choose Q F b K D = indexSensitiveOutput choose Q b F D := by
  unfold output reply indexSensitiveOutput
  refine biUnion_congr rfl fun i _ => ?_
  rw [min_eq_left (show i.val ≤ K-1 by omega)]

theorem used (b K p : ℕ) : level b K (p-1) = indexLevel b (min p K - 1) := by
  unfold level
  congr 1
  omega

theorem finiteSum (hb : 0 < b) (hK : 0 < K) (fits : Q.card ≤ K)
    (cert : ∀ j ≤ last b K, KnownBudgetCertified choose Q (dyadicQuota b j) (F (dyadicQuota b j)))
    (D : List (V × V)) (sub : ∀ d ∈ D, d ∈ Q) :
    (output choose Q F b K D).card ≤
      ∑ j ∈ range (level b K (D.length-1)+1), 2 * F (dyadicQuota b j) := by
  let levels := range (level b K (D.length-1)+1)
  let rows (j : ℕ) := (univ : Finset (Fin D.length)).filter fun i => level b K i.val = j
  let demands (j : ℕ) := (rows j).image D.get
  let table (j : ℕ) := knownBudgetPath choose Q (dyadicQuota b j) (F (dyadicQuota b j))
  let unionAt (j : ℕ) := (demands j).biUnion fun d => pathArcs (table j d)
  have incl : output choose Q F b K D ⊆ levels.biUnion unionAt := by
    intro e m
    obtain ⟨i,_,on⟩ := mem_biUnion.mp m
    have le : level b K i ≤ level b K (D.length-1) :=
      indexLevel_mono hb (min_le_min (by omega) le_rfl)
    exact mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le le),
      mem_biUnion.mpr ⟨D.get i,mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩,on⟩⟩
  apply (card_le_card incl).trans
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro j m
  have hj : j ≤ last b K := (Nat.le_of_lt_succ (mem_range.mp m)).trans (stored hb _ _)
  have allowed : demands j ⊆ Q := by
    intro d hd
    obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    exact sub _ (List.get_mem D i)
  have count : (demands j).card ≤ dyadicQuota b j := by
    by_cases endLevel : j = last b K
    · rw [endLevel] at allowed ⊢
      exact (card_le_card allowed).trans (fits.trans (firstCover hb hK).1)
    apply card_image_le.trans
    rw [← card_range (dyadicQuota b j)]
    apply card_le_card_of_injOn Fin.val _ Fin.val_injective.injOn
    intro i hi
    have eq := (mem_filter.mp hi).2
    have early : i.val < K-1 :=
      lt_of_not_ge fun late => endLevel (eq.symm.trans (reused b late))
    have cover := indexLevel_covers hb i.val
    change indexLevel b (min i.val (K-1)) = j at eq
    rw [min_eq_left early.le] at eq
    rw [eq] at cover
    exact mem_range.mpr cover
  exact theorem15_certified_budget choose Q _ _ (by unfold dyadicQuota; positivity)
    (cert j hj) _ allowed count

end OnlineReachabilityPreservers.SectionFour
