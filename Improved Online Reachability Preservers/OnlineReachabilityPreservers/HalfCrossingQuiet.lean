import OnlineReachabilityPreservers.HalfCrossingRoute

/-! A competing route cannot revisit the river parent on a different block.
Only returns that cross a block boundary enter the argument. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.HalfCrossing
open Detour Finset
local notation "Before" => SourceAudit.BeforeIn
variable {V : Type} [LinearOrder V] {p W h k : ℕ} {rows : Fin p → List V}
  {T : Fin p → Finset V} {G : Fin p → V → Prop}

def Unique (rows : Fin p → List V) :=
  ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y

namespace Chain
variable (w : Chain rows W h T G) {R : Fin p}

theorem margin (one : Unique rows) (river : Before rows R (w.v 0) (w.v w.l))
    (ends : block rows W R (w.v 0) = block rows W R (w.v w.l))
    (diff : ∀ j < w.l, w.r j = R → block rows W R (w.v j) ≠ block rows W R (w.v 0))
    (j : ℕ) (jl : j < w.l) (eq : w.r j = R) : 2 ≤ j ∧ j+3 ≤ w.l := by
  have out (i) (il : i < w.l) (ext : i = 0 ∨ i+1 = w.l) : w.r i ≠ R := by
    intro e
    apply diff i il e
    rcases ext with rfl|last
    · rfl
    have same := w.same i il
    rwa [e,last,← ends] at same
  have pos : 0 < j := Nat.pos_of_ne_zero (fun e => out j jl (.inl e) eq)
  have hi : j+1 < w.l := lt_of_le_of_ne jl (fun e => out j jl (.inr e) eq)
  have step := w.step j jl
  rw [eq] at step
  constructor
  · by_contra! small
    have e : 0+1 = j := by omega
    have first := w.step 0 (by omega)
    exact listBefore_ne first (one (out 0 (by omega) (.inl rfl)) first.1 river.1 first.2.1
      (by rw [e]; exact step.1))
  by_contra! small
  have e : j+1+1 = w.l := by omega
  have last := w.step (j+1) hi
  exact listBefore_ne last (one (out (j+1) hi (.inr e)) last.1 step.2.1 last.2.1
    (by rw [e]; exact river.2.1))

theorem outside (one : Unique rows) (limit : w.l ≤ h+3)
    (river : Before rows R (w.v 0) (w.v w.l)) (start : w.v 0 ∈ T R)
    (ends : block rows W R (w.v 0) = block rows W R (w.v w.l))
    (diff : ∀ j < w.l, w.r j = R → block rows W R (w.v j) ≠ block rows W R (w.v 0))
    (i : ℕ) (il : i < w.l) : w.r i ≠ R := by
  intro e
  let S := (range w.l).filter fun j => w.r j = R
  have non : S.Nonempty := ⟨i,mem_filter.mpr ⟨mem_range.mpr il,e⟩⟩
  let a := S.min' non
  let b := S.max' non
  obtain ⟨la,ea⟩ := mem_filter.mp (show a ∈ S from min'_mem S non)
  obtain ⟨lb,eb⟩ := mem_filter.mp (show b ∈ S from max'_mem S non)
  have al := mem_range.mp la
  have bl := mem_range.mp lb
  have ab : a ≤ b := min'_le S b (max'_mem S non)
  have left := w.margin one river ends diff a al ea
  have right := w.margin one river ends diff b bl eb
  have on := (w.step a al).1
  have atB := w.hit b bl
  have fixedB := w.same b bl
  rw [ea] at on
  rw [eb] at atB fixedB
  have low := w.ordered (w.reduce (Nat.zero_le a) al.le) (by omega) start on
    (fun j _ ja id => ja.not_ge (show a ≤ j from min'_le S j
      (mem_filter.mpr ⟨mem_range.mpr (ja.trans al),id⟩)))
  have high := w.ordered (w.reduce (show b+1 ≤ w.l from bl) le_rfl) (by omega)
    atB river.2.1 (fun j bj jl id => (show b < j from bj).not_ge
      (show j ≤ b from le_max' S j (mem_filter.mpr ⟨mem_range.mpr jl,id⟩)))
  have mid : block rows W R (w.v a) ≤ block rows W R (w.v b) := by
    rcases ab.eq_or_lt with same|lt
    · rw [same]
    have rise := w.rise lt bl (ea.trans eb.symm) (fun s t _ st tb =>
      w.reduce st (tb.trans bl.le))
    rw [ea] at rise
    exact rise.le
  exact diff a al ea (le_antisymm (mid.trans (fixedB.le.trans (high.trans ends.ge))) low)


end Chain
end OnlineReachabilityPreservers.HalfCrossing
