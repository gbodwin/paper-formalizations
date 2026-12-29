import VFTEmulators.Metric

namespace VFTEmulators
open Finset
open scoped ENNReal
noncomputable section
variable {V : Type*} {G H : Graph V} {F : Finset V} {w : Weight V}
  {x y : V} {a : ℝ≥0∞}

/-- Natural-valued walks of finite cost attain the infimum whenever finite. -/
theorem attained (nat : ∀ ⦃x y a⦄, Route G w F x y a → a < ∞ → ∃ n : ℕ, a = n)
    (h : dist G w F x y < ∞) :
    ∃ n : ℕ, dist G w F x y = n ∧ Route G w F x y n := by
  classical
  have ex : ∃ n : ℕ, Route G w F x y n := by
    by_contra! hn
    apply (not_le_of_gt h)
    refine le_dist fun c p => le_of_not_gt fun hc => ?_
    obtain ⟨n,rfl⟩ := nat p hc
    exact hn _ p
  refine ⟨Nat.find ex,le_antisymm (dist_le (Nat.find_spec ex)) ?_,Nat.find_spec ex⟩
  apply le_dist
  intro c p
  rcases lt_or_eq_of_le (le_top : c ≤ ∞) with hc | rfl
  · obtain ⟨n,rfl⟩ := nat p hc
    exact_mod_cast Nat.find_min' ex p
  exact le_top

theorem unit_nat (p : Route G unitW F x y a) (_ : a < ∞) : ∃ n : ℕ, a = n := by
  induction p with
  | nil => exact ⟨0,by simp⟩
  | @cons u v z c _ _ _ ih =>
    obtain ⟨n,h⟩ := ih (ENNReal.add_lt_top.mp (by assumption : unitW u v + c < ∞)).2
    exact ⟨1+n,by simp [unitW,h]⟩

theorem repriced_nat (p : Route H (dist G unitW F) F x y a) (ha : a < ∞) :
    ∃ n : ℕ, a = n := by
  induction p with
  | nil => exact ⟨0,by simp⟩
  | cons _ _ _ ih =>
    obtain ⟨h,h'⟩ := ENNReal.add_lt_top.mp ha
    obtain ⟨n,eq,_⟩ := attained (fun _ _ _ => unit_nat) h
    obtain ⟨m,eq'⟩ := ih h'
    exact ⟨n+m,by simp [eq,eq']⟩

variable [DecidableEq V] {S T : Finset V} {n t : ℕ}

/-- The exact support of an unweighted walk, or of an expanded emulator walk. -/
inductive Trace (R : V → V → ℕ → Finset V → Prop) : V → V → ℕ → Finset V → Prop
| nil (x : V) : Trace R x x 0 {x}
| cons {x y z : V} {m n : ℕ} {S T : Finset V} :
    R x y m S → Trace R y z n T → Trace R x z (m+n) (S ∪ T)

def hop (G : Graph V) (x y : V) (m : ℕ) (S : Finset V) :=
  Adj G x y ∧ m = 1 ∧ S = {x,y}

def leg (G H : Graph V) (x y : V) (m : ℕ) (S : Finset V) :=
  Adj H x y ∧ Trace (hop G) x y m S

variable {R : V → V → ℕ → Finset V → Prop}

theorem trace_info (a : ∀ ⦃x y m S⦄, R x y m S → x ∈ S ∧ y ∈ S ∧ S.card ≤ m+1)
    (p : Trace R x y n S) : x ∈ S ∧ y ∈ S ∧ S.card ≤ n+1 := by
  induction p with
  | nil => simp
  | @cons x y z m n S T e _ ih =>
    obtain ⟨hx,hy,h⟩ := a e
    have hh := card_union_add_card_inter S T
    have hi := card_pos.mpr (show (S ∩ T).Nonempty from ⟨y,mem_inter.mpr ⟨hy,ih.1⟩⟩)
    exact ⟨mem_union_left _ hx,mem_union_right _ ih.2.1,by omega⟩

theorem hop_info (p : Trace (hop G) x y n S) : x ∈ S ∧ y ∈ S ∧ S.card ≤ n+1 := by
  apply trace_info _ p
  rintro x y m U ⟨e,rfl,rfl⟩
  simp [card_pair e.1]

theorem leg_info (p : Trace (leg G H) x y n S) : x ∈ S ∧ y ∈ S ∧ S.card ≤ n+1 :=
  trace_info (fun _ _ _ _ e => hop_info e.2) p

theorem realize (h : ∀ ⦃x y m S⦄, R x y m S → Disjoint S F →
      dist G w F x y ≤ m ∧ x ∈ S ∧ y ∈ S)
    (p : Trace R x y n S) (free : Disjoint S F) : dist G w F x y ≤ n := by
  induction p with
  | nil x =>
    have hx : x ∉ F := disjoint_left.mp free (mem_singleton_self _)
    simp [self _ _ hx]
  | @cons x y z m n S T e _ ih =>
    obtain ⟨hs,ht⟩ := disjoint_union_left.mp free
    rw [Nat.cast_add]
    exact (tri _ _ F x y z).trans (add_le_add (h e hs).1 (ih ht))

theorem hop_realize (p : Trace (hop G) x y n S) (free : Disjoint S F) :
    dist G unitW F x y ≤ n := by
  apply realize _ p free
  rintro x y m U ⟨e,rfl,rfl⟩ h
  have hx : x ∈ ({x,y} : Finset V) := by simp
  have hy : y ∈ ({x,y} : Finset V) := by simp
  refine ⟨?_,hx,hy⟩
  rw [Nat.cast_one]
  exact edge unitW (disjoint_left.mp h hx) (disjoint_left.mp h hy) e

theorem leg_realize (p : Trace (leg G H) x y n S) (free : Disjoint S F) :
    cost G H unitW F x y ≤ n := by
  apply realize _ p free
  rintro x y m U ⟨e,r⟩ h
  obtain ⟨hx,hy,_⟩ := hop_info r
  exact ⟨(edge _ (disjoint_left.mp h hx) (disjoint_left.mp h hy) e).trans
    (hop_realize r h),hx,hy⟩

theorem expand_input (p : Route G unitW F x y a) :
    ∃ m : ℕ, a = m ∧ ∃ S, Trace (hop G) x y m S ∧ Disjoint S F := by
  induction p with
  | nil x => exact ⟨0,by simp,_,.nil _,by simpa⟩
  | @cons x y z c hx e q ih =>
    obtain ⟨m,hm,S,r,hr⟩ := ih
    exact ⟨1+m,by simp [unitW,hm],_,.cons ⟨e,rfl,rfl⟩ r,
      disjoint_union_left.mpr ⟨by simp [hx,q.start],hr⟩⟩

theorem expand (p : Route H (dist G unitW F) F x y a) (ha : a < ∞) :
    ∃ m : ℕ, a = m ∧ ∃ S, Trace (leg G H) x y m S ∧ Disjoint S F := by
  induction p with
  | nil x => exact ⟨0,by simp,_,.nil _,by simpa⟩
  | @cons x y z c hx e q ih =>
    obtain ⟨h,h'⟩ := ENNReal.add_lt_top.mp ha
    obtain ⟨n,eq,r⟩ := attained (fun _ _ _ => unit_nat) h
    obtain ⟨j,hj,S,u,hu⟩ := expand_input r
    obtain ⟨m,hm,T,v,hv⟩ := ih h'
    exact ⟨j+m,by rw [eq,hj,hm,Nat.cast_add],_,.cons ⟨e,u⟩ v,
      disjoint_union_left.mpr ⟨hu,hv⟩⟩

theorem short_expansion (h : cost G H unitW F x y ≤ t) :
    ∃ n : ℕ, cost G H unitW F x y = n ∧ n ≤ t ∧
      ∃ S, Trace (leg G H) x y n S ∧ Disjoint S F := by
  have hf := lt_of_le_of_lt h (lt_top_iff_ne_top.mpr (ENNReal.natCast_ne_top _))
  obtain ⟨m,eq,p⟩ := attained (fun _ _ _ => repriced_nat) hf
  obtain ⟨n,hn,r⟩ := expand p (lt_top_iff_ne_top.mpr (ENNReal.natCast_ne_top _))
  have hc : cost G H unitW F x y = n := eq.trans hn
  rw [hc] at h
  exact ⟨n,hc,by exact_mod_cast h,r⟩

end
end VFTEmulators
