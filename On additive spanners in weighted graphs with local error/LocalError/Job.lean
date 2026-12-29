import LocalError.EndsCost

namespace LocalError.Finish
open Finset SimpleGraph Network Ordered LocalError.Pairwise
variable {V : Type} [DecidableEq V] [Fintype V] {N : Network V}
  {vs : List V} {w : Sym2 V → ℚ} {H : Edges V} {d R : ℕ}

structure Job (V : Type) where
  peak : ℚ
  len : ℚ
  paid : Edges V
  middle : Edges V

def blank : Job V := ⟨0,0,∅,∅⟩

def job (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ)
    (H : Edges V) (m : ℕ) (z : V × V) : Job V :=
  match route G vs w z.1 z.2 with
  | none => blank
  | some p =>
    let D := divide H p m
    ⟨Ordered.top w p, price w p, D.1, D.2⟩

/-- Budget zero in the restricted table enforces membership in the current spanner. -/
def fits (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ)
    (K : Edges V) (z : V × V) (b : ℚ) : Bool :=
  match DP.fetch (z.1,0) (DP.table G vs w K z.2 0).rows with
  | none => false
  | some p => decide (price w p ≤ b)

def visit (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ)
    (c : ℚ) (K : Edges V) (z : V × V) (D : Job V) :=
  if fits G vs w K z (D.len+c*D.peak) then K else K ∪ D.middle

variable [DecidableRel N.G.Adj]

theorem fits_spec (hv : ∀ v, v ∈ vs) (hw : ∀ e, (w e : ℝ) = N.w e)
    (K : Edges V) (z : V × V) (b : ℚ) :
    fits N.G vs w K z b = true ↔ N.Route K z.1 z.2 b := by
  let T := DP.table N.G vs w K z.2 0
  have h : DP.Best K w (Fintype.card V-1) 0 (DP.fetch (z.1,0) T.rows) := DP.sweep_best hv le_rfl
  constructor
  · intro hf
    unfold fits at hf
    split at hf
    · contradiction
    next p hp =>
      refine ⟨p,missing_zero _ (Nat.eq_zero_of_le_zero (h.1 p hp).2),?_⟩
      rw [← price_cast hw]
      exact_mod_cast of_decide_eq_true hf
  rintro ⟨p,hp,hb⟩
  obtain ⟨hm,hl⟩ := bypass_bounds (H := K) p
  have m0 : missing K p = 0 := by
    unfold missing
    rw [List.filter_eq_nil_iff.mpr (by intro e he; simp [hp _ he])]
    rfl
  obtain ⟨q,hq,hc⟩ := h.2 p.bypass ⟨by have := p.bypass_isPath.length_lt;omega,hm.trans m0.le⟩
  have hle := ((DP.compare hw hc).elim LT.lt.le fun hh => hh.1.le).trans (hl.trans hb)
  rw [← price_cast hw] at hle
  unfold fits
  rw [show DP.fetch (z.1,0) (DP.table N.G vs w K z.2 0).rows = some q from hq]
  exact decide_eq_true (by exact_mod_cast hle)

theorem job_spec (hv : ∀ v, v ∈ vs) (hw : ∀ e, (w e : ℝ) = N.w e)
    (L : N.Light d H) (m : ℕ) (six : Bool) (ε : ℚ)
    (he : 0 ≤ (ε:ℝ)) (hr : 8 ≤ R*(ε:ℝ)) (z : V × V) :
    let D := job N.G vs w H m z
    let c := (base six : ℚ)+ε
    N.Valid D.paid ∧ D.paid.card ≤ 2*m ∧ 0 ≤ (D.peak:ℝ) ∧
    ∀ K, H ⊆ K → D.paid ⊆ K → N.Valid K →
      let J := visit N.G vs w c K z D
      N.Valid J ∧ K ⊆ J ∧ N.Pays K J (scale six d*(m+1)) R ε D.peak ∧
        N.Good J z (base six+(ε:ℝ)) := by
  unfold job
  split
  next h =>
    refine ⟨by simp [blank,Valid],by simp [blank],by simp [blank],?_⟩
    intro K _ _ vk
    simp only [visit,blank,union_empty,ite_self]
    exact ⟨vk,Subset.rfl,le_rfl,fun q => (absent hv h q).elim⟩
  next p h =>
    obtain ⟨hs,hmin⟩ := route_spec hv hw h
    obtain ⟨hw0,hW⟩ := peak_bound p
    obtain ⟨hF,hf,step⟩ := divide_spec L p hs hW m six he hw0 hr
    refine ⟨hF,hf,by dsimp;rw [top_cast hw];exact hw0,?_⟩
    intro K inc sub vk
    have good {J : Edges V} (hr : N.Route J z.1 z.2
        (N.cost p+(base six+(ε:ℝ))*N.peak p)) : N.Good J z (base six+(ε:ℝ)) :=
      fun q hq => hr.weaken (add_le_add (hs q)
        (mul_le_mul_of_nonneg_left (hmin q hq) (by positivity)))
    dsimp only [visit]
    rw [top_cast hw]
    split
    next hfit =>
      rw [fits_spec hv hw,Rat.cast_add,price_cast hw,Rat.cast_mul,Rat.cast_add,
        Rat.cast_natCast,top_cast hw] at hfit
      exact ⟨vk,Subset.rfl,le_rfl,good hfit⟩
    next hfit =>
      rw [fits_spec hv hw,Rat.cast_add,price_cast hw,Rat.cast_mul,Rat.cast_add,
        Rat.cast_natCast,top_cast hw] at hfit
      obtain ⟨vJ,hp,hg⟩ := step K inc sub vk hfit
      exact ⟨vJ,subset_union_left,hp,good hg⟩

end LocalError.Finish
