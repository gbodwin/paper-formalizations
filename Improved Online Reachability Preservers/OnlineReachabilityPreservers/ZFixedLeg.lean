import OnlineReachabilityPreservers.ZFixedReserve

/-! Use the original indices even after several selections of incidences.
The existing three-step counting theorem needs reversible comparisons
in the selected pieces, with reversals in the original family. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.FixedReturn
open Finset Detour OrderedExpansion OnlineReachabilityPreservers.Span
local notation "Before" => SourceAudit.BeforeIn
variable {n p W r k : ℕ} {rows kept : Fin p → List (Fin n)}
  {S U T : Fin p → Finset (Fin n)} {i : Fin p} {x y : Fin n}

theorem reflect (base : Base rows kept k) (step : Before rows i x y)
    (left : x ∈ kept i) (right : y ∈ kept i) : Before kept i x y := by
  refine ⟨left,right,?_⟩
  by_contra! le
  rcases le.lt_or_eq with lt|eq
  · exact step.2.2.not_ge (base.lift (show Before kept i y x from ⟨right,left,lt⟩)).2.2.le
  exact listBefore_ne step ((List.idxOf_inj right).mp eq).symm

theorem leg (base : Base rows kept k)
    (inside : ∀ i v, v ∈ kept i → v ∈ T i) (sub : ∀ i, T i ⊆ U i)
    (first : Stock rows W r S U) (second : Stock rows W r U T)
    (step : Before kept i x y) (same : block rows W i x = block rows W i y) :
    Leg rows (fun j => (U j).toList) kept r i x y := by
  let mid (j) := (U j).toList
  have hit := inside i y step.2.1
  refine ⟨step,?_⟩
  intro q small P t u on ne mem le
  have visible : Seen T t := ⟨P,inside P t on⟩
  have absent {j} (e : T j = ∅) : kept j = [] := by
    by_contra bad
    obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ bad
    have := inside j v hv
    simp [e] at this
  have path : ∃ z a, Guarded rows (fun _ v => v ≠ t) y z a ∧
      a.Nodup ∧ a.length ≤ r ∧ z ∈ rows i ∧ block rows W i z < block rows W i y ∧
      ∀ j ∈ a, code mid kept j = q := by
    rcases (show q = 0 ∨ q = 1 by omega) with rfl|rfl
    · obtain ⟨z,a,walk,nd,len,loc,lt,dead⟩ := first i y (sub i hit)
      refine ⟨z,a,walk.mono (fun {_ _ _} e => e) ?_,nd,len,loc,lt,?_⟩
      · intro _ v off eq
        subst v
        exact off ⟨P,sub P (inside P t on)⟩
      intro j m
      have e := (dead j m).2
      simp [code,mid,e,absent (subset_empty.mp ((sub j).trans_eq e))]
    obtain ⟨z,a,walk,nd,len,loc,lt,dead⟩ := second i y hit
    refine ⟨z,a,walk.mono (fun {_ _ _} e => e) ?_,nd,len,loc,lt,?_⟩
    · intro _ v off eq
      subst v
      exact off visible
    intro j m
    obtain ⟨live,e⟩ := dead j m
    simp [code,mid,absent e,live.ne_empty]
  obtain ⟨z,a,trail,nd,len,loc,lt,mark⟩ := path
  have vx : (rows i).idxOf z < (rows i).idxOf x := by
    rw [← same] at lt
    exact lt_of_not_ge fun ge => lt.not_ge (Nat.div_le_div_right ge)
  have vu : Before rows i z u := by
    rcases le.lt_or_eq with less|eq
    · have e := base.lift (show Before kept i x u from ⟨step.1,mem,less⟩)
      exact ⟨loc,e.2.1,vx.trans e.2.2⟩
    obtain rfl := (List.idxOf_inj step.1).mp eq
    exact ⟨loc,(base.lift step).1,vx⟩
  have backward : Trail rows mid kept t y z [q] r :=
    fun _ => ⟨a,trail,nd,len,fun j m => List.mem_singleton.mpr (mark j m)⟩
  have last : Trail rows mid kept t z u [i.val+2] 1 :=
    fun _ => ⟨[i],.cons ⟨vu,ne⟩ (.nil _),by simp,le_rfl,by simp [OrderedExpansion.active (mid := mid) step.1]⟩
  exact backward.join last

end OnlineReachabilityPreservers.FixedReturn
