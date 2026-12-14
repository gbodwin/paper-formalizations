import OnlineReachabilityPreservers.QuayCleaning

/-! Keep every long row and at most one comparison on each short row.
The choices may depend on the particular obstruction being tested. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Bay
open River MixedBlock Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {rows cut : Fin p → List (Fin n)} {T : Fin p → Finset (Fin n)}

def WideMeet (rows : Fin p → List (Fin n)) (W : ℕ) : Prop :=
  ∀ ⦃i j x y⦄, W < (rows i).length → i ≠ j → x ∈ rows i → x ∈ rows j →
    y ∈ rows i → y ∈ rows j → x = y

/-- Every directed triangle is confined to short paths. -/
def WideSafe (rows : Fin p → List (Fin n)) (W : ℕ) : Prop :=
  ∀ ⦃a b c x y z⦄, W < (rows a).length → Before rows a x y →
    Before rows b y z → Before rows c z x → False

structure Trace (rows cut : Fin p → List (Fin n)) (W : ℕ) : Prop where
  sub : ∀ i, (cut i).Sublist (rows i)
  keep : ∀ i, W < (rows i).length → cut i = rows i
  meet : LinearMeet cut
  safe : NoDirectedComparisonTriangle cut

theorem Trace.up (h : Trace rows cut W) (ss : ∀ i, (rows i).Nodup)
    {i x y} (step : Before cut i x y) : Before rows i x y :=
  listBefore_of_sublist (ss i) (h.sub i) step

theorem Trace.down (h : Trace rows cut W) {i x y} (long : W < (rows i).length)
    (step : Before rows i x y) : Before cut i x y := by
  unfold SourceAudit.BeforeIn
  rw [h.keep i long]
  exact step

theorem Trace.free (h : Trace rows cut W) (ss : ∀ i, (rows i).Nodup)
    (free : BridgeFree (Before rows) 8) : BridgeFree (Before cut) 8 :=
  localOrderAdmissible_of_sublist (half:=false) ss h.sub free

theorem trace_of_steps (ss : ∀ i, (rows i).Nodup) (meet : WideMeet rows W) (free : BridgeFree (Before rows) 8)
    (safe : WideSafe rows W)
    (F : Fin p → Fin n → Fin n → Prop)
    (steps : ∀ ⦃i x y⦄, F i x y → Before rows i x y)
    (single : ∀ ⦃i x y u v⦄, (rows i).length ≤ W → F i x y → F i u v → x = u ∧ y = v)
    (rank : Fin n → ℕ) (inc : ∀ ⦃i x y⦄, F i x y → rank x < rank y) :
    ∃ cut, Trace rows cut W ∧ ∀ ⦃i x y⦄, F i x y → Before cut i x y := by
  classical
  let cut (i : Fin p) := if W < (rows i).length then rows i else
    (rows i).filter fun z => decide (∃ x y, F i x y ∧ (z = x ∨ z = y))
  have keep (i) (long : W < (rows i).length) : cut i = rows i := ite_eq_left long
  have sub (i) : (cut i).Sublist (rows i) := by
    unfold cut
    split
    · exact List.Sublist.refl _
    · exact List.filter_sublist
  have pair {i x y} (short : (rows i).length ≤ W)
      (a : x ∈ cut i) (b : y ∈ cut i) (ne : x ≠ y) : F i x y ∨ F i y x := by
    simp only [cut,ite_eq_right (not_lt.mpr short),List.mem_filter,decide_eq_true_eq] at a b
    obtain ⟨_,u,v,e,h⟩ := a
    obtain ⟨_,s,t,f,k⟩ := b
    obtain ⟨rfl,rfl⟩ := single short e f
    rcases h with rfl|rfl <;> rcases k with rfl|rfl
    · exact (ne rfl).elim
    · exact Or.inl e
    · exact Or.inr e
    · exact (ne rfl).elim
  have forward : ∀ ⦃i j x y⦄, F i x y → F j y x → False :=
    fun _ _ _ _ e f => (inc e).not_ge (inc f).le
  have up {i x y} (e : Before cut i x y) := listBefore_of_sublist (ss i) (sub i) e
  have rise {i x y} (h : ¬ W < (rows i).length) (e : Before cut i x y) : rank x < rank y := by
    rcases pair (not_lt.mp h) e.1 e.2.1 (listBefore_ne e) with f|f
    · exact inc f
    exact ((up e).2.2.not_ge (steps f).2.2.le).elim
  refine ⟨cut,⟨sub,keep,?_,?_⟩,?_⟩
  · intro i j x y diff a b c d
    by_cases ii : W < (rows i).length
    · exact meet ii diff ((sub i).subset a) ((sub j).subset b) ((sub i).subset c) ((sub j).subset d)
    by_cases jj : W < (rows j).length
    · exact meet jj diff.symm ((sub j).subset b) ((sub i).subset a) ((sub j).subset d) ((sub i).subset c)
    by_contra ne
    rcases pair (not_lt.mp ii) a c ne with e|e <;> rcases pair (not_lt.mp jj) b d ne with f|f
    · exact no_parallel_list_steps free.halfFree (by decide) diff (steps e) (steps f)
    · exact forward e f
    · exact forward e f
    · exact no_parallel_list_steps free.halfFree (by decide) diff (steps e) (steps f)
  · intro i j k x y z e f g
    by_cases a : W < (rows i).length
    · exact safe a (up e) (up f) (up g)
    by_cases b : W < (rows j).length
    · exact safe b (up f) (up g) (up e)
    by_cases c : W < (rows k).length
    · exact safe c (up g) (up e) (up f)
    exact (rise a e).not_ge ((rise b f).trans (rise c g)).le
  intro i x y f
  have xy := steps f
  by_cases long : W < (rows i).length
  · unfold SourceAudit.BeforeIn
    rw [keep i long]
    exact xy
  have both : x ∈ cut i ∧ y ∈ cut i := by
    simp only [cut,ite_eq_right long,List.mem_filter,decide_eq_true_eq]
    exact ⟨⟨xy.1,x,y,f,.inl rfl⟩,xy.2.1,x,y,f,.inr rfl⟩
  rcases listBefore_total both.1 both.2 (listBefore_ne xy) with ok|bad
  · exact ok
  exact False.elim (xy.2.2.not_ge (listBefore_of_sublist (ss i) (sub i) bad).2.2.le)

end OnlineReachabilityPreservers.Bay
