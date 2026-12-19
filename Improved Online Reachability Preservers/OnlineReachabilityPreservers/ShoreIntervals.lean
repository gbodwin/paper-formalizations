import OnlineReachabilityPreservers.ShoreColor

/-! A test using only the intervals of possible scores. Give each
direction its own order on the blocks. A rank class with no strictly
separated pair admits a nonincreasing choice of scores in that order,
even when the intervals have no common point. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Shore
open Finset HalfCrossing Comparison RowBand
local notation "Before" => SourceAudit.BeforeIn
variable {n p W q M r : ℕ} {src rows : Family n p} {i : Fin p} {x y z : Fin n}

def Ahead (src : Family n p) (W : ℕ) (i : Fin p) (x y : Fin n) :=
  side src W i x = side src W i y ∧
    if side src W i x then block src W i x < block src W i y
    else block src W i y < block src W i x

theorem Ahead.trans (a : Ahead src W i x y) (b : Ahead src W i y z) :
    Ahead src W i x z := by
  refine ⟨a.1.trans b.1,?_⟩
  have u := a.2
  have v := b.2
  rw [← a.1] at v
  split <;> rename_i h <;> simp only [h,ite_true] at u v
  · exact u.trans v
  exact v.trans u

noncomputable def lowEnd (src : Family n p) (W : ℕ) : Score n p :=
  fun i x => min (left src W i x).val (right src W i x).val

noncomputable def highEnd (src : Family n p) (W : ℕ) : Score n p :=
  fun i x => max (left src W i x).val (right src W i x).val

def Separated (src rows : Family n p) (W : ℕ) (i : Fin p) (x y : Fin n) :=
  x ∈ rows i ∧ y ∈ rows i ∧ Ahead src W i x y ∧ highEnd src W i x < lowEnd src W i y

theorem interval_paint (pq : 0 < q)
    (short : ∀ i, ∀ x ∈ rows i, ¬ Run (Separated src rows W i) q x) :
    ∃ f, Between src W f ∧ Paint src rows W q f := by
  classical
  choose c proper using fun i => rank (Separated src rows W i) pq
  let S (i x) := (rows i).toFinset.filter fun y =>
    c i x = c i y ∧ (x = y ∨ Ahead src W i x y)
  let f (i x) := max (lowEnd src W i x) ((S i x).sup (lowEnd src W i))
  have diag (i x) : lowEnd src W i x ≤ highEnd src W i x := min_le_max
  have upper (i x) (hx : x ∈ rows i) : f i x ≤ highEnd src W i x := by
    refine max_le (diag i x) (Finset.sup_le fun y h => ?_)
    obtain ⟨mem,eq,same | next⟩ := mem_filter.mp h
    · exact same ▸ diag i x
    have hy := List.mem_toFinset.mp mem
    exact le_of_not_gt fun gt => proper i x y (short i x hx) (short i y hy)
      ⟨hx,hy,next,gt⟩ eq
  let F (i x) := min (f i x) (highEnd src W i x)
  refine ⟨F,fun i x => ⟨le_min (le_max_left ..) (diag i x),min_le_right ..⟩,c,?_⟩
  intro i x hx y hy edge same
  have forward : Ahead src W i x y := by
    refine ⟨congrArg Prod.fst edge.1,?_⟩
    rcases edge.2.2 with ⟨s,_,lo,_⟩ | ⟨s,_,lo,_⟩
    · simp only [s,ite_true]
      exact lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.two_pow_pos _)) lo
    simp only [s,Bool.false_eq_true,ite_false]
    exact lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.two_pow_pos _)) lo
  have inside : y ∈ S i x := mem_filter.mpr ⟨List.mem_toFinset.mpr hy,same,.inr forward⟩
  have sub : S i y ⊆ S i x := by
    intro z hz
    obtain ⟨on,id,eq | lt⟩ := mem_filter.mp hz
    · exact eq ▸ inside
    exact mem_filter.mpr ⟨on,same.trans id,.inr (forward.trans lt)⟩
  have le : f i y ≤ f i x := by
    apply le_trans _ (le_max_right _ _)
    exact max_le (le_sup (f := lowEnd src W i) inside) (Finset.sup_mono sub)
  exact edge.2.1.not_ge ((min_le_left ..).trans (le_min le (le.trans (upper i x hx))))

theorem interval_flat (ss : ∀ i, (src i).Nodup) (free : HalfBridgeFree (Before src) 6)
    (one : Unique src) (hp : 0 < p) (long : p ≤ M) (cap : mass src ≤ M)
    (part : ∀ i, (rows i).Sublist (src i)) (share : M ≤ r*mass rows)
    (go : ∀ i, ∀ x ∈ rows i, Moves src (M/p) i x) (pq : 0 < q)
    (short : ∀ i, ∀ x ∈ rows i, ¬ Run (Separated src rows (M/p) i) q x) :
    Flat n p 6 M (Crest.fee (cost q r)) := by
  obtain ⟨f,score,paint⟩ := interval_paint pq short
  exact painted_flat ss free one hp long cap part share go score pq paint

end OnlineReachabilityPreservers.Shore
