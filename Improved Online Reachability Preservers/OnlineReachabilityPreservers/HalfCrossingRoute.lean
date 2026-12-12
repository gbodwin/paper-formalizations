import OnlineReachabilityPreservers.SpanTrace

/-! Project a chain of steps on different blocks back to the parent rows.
It suffices to forbid distinct-row returns to strictly earlier blocks.
Short directed cycles within a block cause no problem here. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.HalfCrossing
open Detour Finset
local notation "Before" => SourceAudit.BeforeIn

def block {V : Type} [LinearOrder V] {p : ℕ} (rows : Fin p → List V)
    (W : ℕ) (i : Fin p) (x : V) := (rows i).idxOf x / W

def Cross {V : Type} [LinearOrder V] {p : ℕ} (rows : Fin p → List V)
    (W : ℕ) (i : Fin p) (x : V) (h : ℕ) : Prop :=
  ∃ y a, Route rows x y a ∧ a.Nodup ∧ i ∉ a ∧ a.length ≤ h ∧
    y ∈ rows i ∧ block rows W i y < block rows W i x

structure Chain {V : Type} [LinearOrder V] {p : ℕ} (rows : Fin p → List V) (W h : ℕ)
    (T : Fin p → Finset V) (G : Fin p → V → Prop) where
  l : ℕ
  v : ℕ → V
  r : ℕ → Fin p
  step : ∀ j < l, Before rows (r j) (v j) (v (j+1))
  guard : ∀ j < l, G (r j) (v (j+1))
  hit : ∀ j < l, v (j+1) ∈ T (r j)
  same : ∀ j < l, block rows W (r j) (v j) = block rows W (r j) (v (j+1))
  apart : ∀ a b, a < b → b < l → r a = r b →
    block rows W (r a) (v a) ≠ block rows W (r a) (v b)
  size : ∀ a b, a < b → b < l → r a = r b → b-(a+1) ≤ h
  quiet : ∀ i x, x ∈ T i → ¬ Cross rows W i x h

namespace Chain
variable {V : Type} [LinearOrder V] {p W h : ℕ} {rows : Fin p → List V}
  {T : Fin p → Finset V} {G : Fin p → V → Prop}
  (w : Chain rows W h T G) {a b : ℕ}

def Reduced (a b : ℕ) :=
  ∃ u, Guarded rows G (w.v a) (w.v b) u ∧ u.Nodup ∧ u.length ≤ b-a ∧
    ∀ i ∈ u, ∃ j, a ≤ j ∧ j < b ∧ w.r j = i

theorem ordered (red : w.Reduced a b) {i : Fin p} (small : b-a ≤ h)
    (start : w.v a ∈ T i) (stop : w.v b ∈ rows i)
    (off : ∀ j, a ≤ j → j < b → w.r j ≠ i) :
    block rows W i (w.v a) ≤ block rows W i (w.v b) := by
  obtain ⟨u,route,nd,len,used⟩ := red
  apply le_of_not_gt
  intro drop
  refine w.quiet i _ start ⟨_,_,route.route,nd,?_,len.trans small,stop,drop⟩
  intro hit
  obtain ⟨j,lo,hi,eq⟩ := used _ hit
  exact off j lo hi eq

/-- Between consecutive visits to one parent the shorter segment
has an independent reduction. Chain these comparisons in block order. -/
theorem rise {a b : ℕ} (ab : a < b) (bl : b < w.l) (same : w.r a = w.r b)
    (inner : ∀ s t, a < s → s ≤ t → t ≤ b → w.Reduced s t) :
    block rows W (w.r a) (w.v a) < block rows W (w.r a) (w.v b) := by
  by_cases another : ∃ i, a < i ∧ i < b ∧ w.r i = w.r a
  · obtain ⟨i,ai,ib,eq⟩ := another
    have left := rise ai (ib.trans bl) eq.symm (fun s t hs st ht =>
      inner s t hs st (ht.trans ib.le))
    have right := rise ib bl (eq.trans same) (fun s t hs st ht =>
      inner s t (ai.trans hs) st ht)
    rw [eq] at right
    exact left.trans right
  have stop := (w.step b bl).1
  rw [← same] at stop
  have weak := w.ordered (inner (a+1) b (by omega) ab le_rfl)
    (w.size a b ab bl same) (w.hit a (ab.trans bl)) stop
    (fun j aj jb e => another ⟨j,aj,jb,e⟩)
  rw [← w.same a (ab.trans bl)] at weak
  exact weak.lt_of_ne (w.apart a b ab bl same)
termination_by b-a
decreasing_by all_goals omega

theorem reduce {a b : ℕ} (ab : a ≤ b) (bl : b ≤ w.l) : w.Reduced a b := by
  rcases ab.eq_or_lt with eq|lt
  · subst b
    exact ⟨[],.nil _,by simp,by simp,by simp⟩
  let S := (Ico a b).filter fun j => w.r j = w.r a
  have non : S.Nonempty := ⟨a,mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl,lt⟩,rfl⟩⟩
  let z := S.max' non
  obtain ⟨range,eq⟩ := mem_filter.mp (show z ∈ S from max'_mem S non)
  obtain ⟨az,zb⟩ := mem_Ico.mp range
  have inner (s t : ℕ) (hs : a < s) (st : s ≤ t) (ht : t ≤ z) : w.Reduced s t :=
    reduce st (by omega)
  have step : Before rows (w.r z) (w.v a) (w.v (z+1)) := by
    rcases az.eq_or_lt with e | strict
    · rw [e]; exact w.step _ (by omega)
    have up := w.rise strict (zb.trans_le bl) eq.symm inner
    rw [← eq] at up
    have on := (w.step a (by omega)).1
    rw [← eq] at on
    refine ⟨on,(w.step z (by omega)).2.1,lt_trans ?_ (w.step z (by omega)).2.2⟩
    exact lt_of_not_ge fun ge => up.not_ge (Nat.div_le_div_right ge)
  obtain ⟨u,tail,nd,len,used⟩ := reduce (show z+1 ≤ b by omega) bl
  refine ⟨w.r z :: u,.cons ⟨step,w.guard z (by omega)⟩ tail,
    List.nodup_cons.mpr ⟨?_,nd⟩,by rw [List.length_cons]; omega,?_⟩
  · intro hit
    obtain ⟨j,lo,hi,id⟩ := used _ hit
    have : j ≤ z := le_max' S j (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,hi⟩,id.trans eq⟩)
    omega
  intro i hi
  rcases List.mem_cons.mp hi with rfl|mem
  · exact ⟨z,az,zb,rfl⟩
  obtain ⟨j,lo,hi,id⟩ := used _ mem
  exact ⟨j,by omega,hi,id⟩
termination_by b-a
decreasing_by all_goals (simp only [z,S] at *; omega)

end Chain
end OnlineReachabilityPreservers.HalfCrossing
