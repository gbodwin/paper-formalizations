import OnlineReachabilityPreservers.RiverThird
import OnlineReachabilityPreservers.RiverLocal

/-! Choose the retained incidences separately at each vertex.
Every column keeps at least a third of its marked rows. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.River
open Finset
variable {n p W : ℕ} {rows : Fin p → List (Fin n)}

noncomputable def column (rows : Fin p → List (Fin n)) (W : ℕ) (x : Fin n) : Finset (Fin p) := by
  classical
  exact univ.filter fun i => x ∈ rows i ∧ Crossing rows W i x

theorem mem_column {x : Fin n} {i : Fin p} :
    i ∈ column rows W x ↔ x ∈ rows i ∧ Crossing rows W i x := by
  classical
  simp [column]

def Enough (rows : Fin p → List (Fin n)) (W : ℕ) (x : Fin n) (S : Finset (Fin p)) : Prop :=
  ∀ i ∈ S, ∀ P ∈ S, P ≠ i →
    ∃ y B C D, EightReturn rows i x y B C D ∧
      (rows i).idxOf y/W < (rows i).idxOf x/W ∧ B ≠ P

theorem column_third (rows : Fin p → List (Fin n)) (W : ℕ) (x : Fin n) :
    ∃ S ⊆ column rows W x, (column rows W x).card ≤ 3*S.card ∧ Enough rows W x S := by
  classical
  let A := column rows W x
  have supply (i : Fin p) : ∃ B, i ∈ A →
      ∃ y C D, EightReturn rows i x y B C D ∧ (rows i).idxOf y/W < (rows i).idxOf x/W := by
    by_cases h : i ∈ A
    · obtain ⟨y,B,C,D,ret,low⟩ := (mem_column.mp h).2
      exact ⟨B,fun _ => ⟨y,C,D,ret,low⟩⟩
    exact ⟨i,fun m => (h m).elim⟩
  choose f spec using supply
  have off (i) (m : i ∈ A) : f i ≠ i := by
    obtain ⟨_,_,_,ret,_⟩ := spec i m
    exact ret.2.1.symm
  obtain ⟨S,sub,lower,away⟩ := third A f off
  refine ⟨S,sub,lower,?_⟩
  intro i hi P hp _
  obtain ⟨y,C,D,ret,le⟩ := spec i (sub hi)
  exact ⟨y,_,C,D,ret,le,fun eq => away i hi (eq.symm ▸ hp)⟩

/-- Maximize locally, so the rule also keeps the entire column when
every marked river can choose between two first labels. -/
theorem best_column (rows : Fin p → List (Fin n)) (W : ℕ) (x : Fin n) :
    ∃ S ⊆ column rows W x, Enough rows W x S ∧ (column rows W x).card ≤ 3*S.card ∧
      ∀ U ⊆ column rows W x, Enough rows W x U → U.card ≤ S.card := by
  classical
  let selections := (column rows W x).powerset.filter (Enough rows W x)
  obtain ⟨U,sub,pay,ok⟩ := column_third rows W x
  have use (u) (s : u ⊆ column rows W x) (a : Enough rows W x u) : u ∈ selections :=
    mem_filter.mpr ⟨mem_powerset.mpr s,a⟩
  obtain ⟨S,mem,top⟩ := exists_max_image selections card ⟨U,use U sub ok⟩
  exact ⟨S,mem_powerset.mp (mem_filter.mp mem).1,(mem_filter.mp mem).2,
    pay.trans (Nat.mul_le_mul_left 3 (top _ (use U sub ok))),fun u s a => top _ (use u s a)⟩

noncomputable def tally (rows : Fin p → List (Fin n)) (W : ℕ) := ∑ x, (column rows W x).card

theorem columns (rows : Fin p → List (Fin n)) (W : ℕ) :
    ∃ T, (∀ i, T i ⊆ (rows i).toFinset) ∧ (∀ i, ∀ x ∈ T i, Crossing rows W i x) ∧
      LocalReserve rows W T ∧ tally rows W ≤ 3*∑ i, (T i).card ∧
      ∀ U : Fin n → Finset (Fin p), (∀ x, U x ⊆ column rows W x) → (∀ x, Enough rows W x (U x)) →
        (∑ x, (U x).card) ≤ ∑ i, (T i).card := by
  classical
  choose S part safe lower top using best_column rows W
  let T (i : Fin p) := univ.filter fun x => i ∈ S x
  have mem (i x) : x ∈ T i ↔ i ∈ S x := by simp [T]
  have hit (i x) (on : x ∈ T i) := mem_column.mp (part x ((mem i x).mp on))
  have total : (∑ i, (T i).card) = ∑ x, (S x).card := by
    simp only [T,card_filter]
    rw [sum_comm]
    simp
  refine ⟨T,fun i x on => List.mem_toFinset.mpr (hit i x on).1,fun i x on => (hit i x on).2,
    fun i x on j live => safe x i ((mem i x).mp on) j ((mem j x).mp live),?_,?_⟩
  · rw [total,mul_sum]
    exact sum_le_sum fun x _ => lower x
  intro U sub ok
  rw [total]
  exact sum_le_sum fun x _ => top x _ (sub x) (ok x)

end OnlineReachabilityPreservers.River
