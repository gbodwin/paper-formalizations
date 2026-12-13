import OnlineReachabilityPreservers.LastArcLayers

/-! One round advances by at least b+1 earlier blocks on the same
path and at least b+1 later paths through the same vertex. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.LastArc
open Finset Detour OrderedExpansion NarrowBudget HalfCrossing AllCrossings
local notation "Before" => SourceAudit.BeforeIn
variable {n p W h L : ℕ} {src rows : Fin p → List (Fin n)} {i j c a : Fin p} {x y z t : Fin n}

open Comparison
open scoped Classical
variable {b d : ℕ}

noncomputable def later (rows : Family n p) (i : Fin p) (y : Fin n) :=
  (univ.filter fun j => i < j ∧ y ∈ rows j).card

theorem drop (lt : i < j) (on : y ∈ rows j) : later rows j y < later rows i y := by
  apply card_lt_card
  refine ⟨?_,?_⟩
  · intro a m
    obtain ⟨u,l,h⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨u,lt.trans l,h⟩
  intro sub
  exact lt_irrefl j (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ j,lt,on⟩))).2.1

theorem rank {L : ℕ} (hit : y ∈ peel src rows W b i)
    {whole : Family n p} (under : ∀ j, (rows j).Sublist (whole j))
    (bound : ∀ j, y ∈ rows j → L ≤ later whole j y) :
    L+(b+1) ≤ later whole i y := by
  have no := (of_decide_eq_true (List.mem_filter.mp hit).2).1
  let B := univ.filter fun j => i < j ∧ y ∈ whole j ∧ L ≤ later whole j y
  have cost : B.card ≤ later whole i y - L := by
    rw [← Nat.card_Ico]
    refine card_le_card_of_injOn (s := B) (fun j => later whole j y) ?_ ?_
    · intro j m
      obtain ⟨_,lt,h,low⟩ := mem_filter.mp m
      exact mem_Ico.mpr ⟨low,drop lt h⟩
    intro a ha c hc e
    have ma := (mem_filter.mp ha).2.2.1
    have mc := (mem_filter.mp hc).2.2.1
    rcases lt_trichotomy a c with lt|eq|lt
    · exact ((drop lt mc).ne e.symm).elim
    · exact eq
    exact ((drop lt ma).ne e).elim
  by_contra! bad
  refine no ⟨B,by simp [B],by omega,?_⟩
  intro j a x z exposed
  have m := exposed.1.1.last.1
  exact .inr (.inl (mem_filter.mpr ⟨mem_univ _,exposed.1.2.1,(under j).subset m,bound j m⟩))

theorem column_val (ss : ∀ i, (src i).Nodup) (W : ℕ) (i : Fin p) (y : Fin n) :
    (column src W (i,y)).val = block src W i y := by
  apply min_eq_right
  have low : (src i).length ≤ n := by
    rw [← List.toFinset_card_of_nodup (ss i)]
    simpa using card_le_univ (src i).toFinset
  exact (Nat.div_le_self _ W).trans ((List.idxOf_le_length ..).trans low)

theorem distance {L : ℕ} (ss : ∀ i, (src i).Nodup) (hit : y ∈ peel src rows W b i)
    (bound : ∀ x ∈ rows i, L ≤ block src W i x) :
    L+(b+1) ≤ block src W i y := by
  have no := (of_decide_eq_true (List.mem_filter.mp hit).2).2
  let B := univ.filter fun c : Fin (n+1) => c.val ∈ Ico L (block src W i y)
  have cost : B.card ≤ block src W i y - L := by
    rw [← Nat.card_Ico]
    exact card_le_card_of_injOn (s := B) Fin.val (fun _ m => (mem_filter.mp m).2)
      (fun _ _ _ _ => Fin.ext)
  by_contra! bad
  refine no ⟨B,?_,by omega,?_⟩
  · simp [B,column_val ss]
  intro j a x z exposed
  left
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [column_val ss]
  exact mem_Ico.mpr ⟨bound x exposed.1.1.first.1,exposed.2.1⟩

theorem depth (ss : ∀ i, (src i).Nodup) (hit : y ∈ level src rows W b d i) :
    d*(b+1) ≤ block src W i y ∧ d*(b+1) ≤ later rows i y := by
  induction d generalizing i y with
  | zero => simp
  | succ d ih =>
    rw [Nat.succ_mul]
    rw [level] at hit
    exact ⟨distance ss hit (fun _ m => (ih m).1),
      rank hit (below src rows W b d) (fun _ m => (ih m).2)⟩

end OnlineReachabilityPreservers.LastArc
