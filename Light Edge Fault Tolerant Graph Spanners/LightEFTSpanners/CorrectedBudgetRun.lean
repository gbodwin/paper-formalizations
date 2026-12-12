import LightEFTSpanners.CorrectedBudgetProbe

/-! An unsuccessful budget is allowed to produce a partial set.
Its size and expenditure are still bounded. At any budget at least
twice the cost of a feasible comparator, all cuts must be covered. -/
namespace LightEFTSpanners.SeedBudget
open Finset SeedRounding HalfSupport RationalVertex
variable {A : Type*} [DecidableEq A] [Fintype A] {C : Set (Finset A)} {w : A → ℕ}
  {test : Probe A} {k H : ℕ} {es : List A} {F R E : Finset A}

def Progress (E : Finset A) (C : Set (Finset A)) (k : ℕ) :=
  ∀ F ⊆ E, ∀ x, Feasible C k F x → Extreme (Feasible C k F) x →
    ¬ Covers C k F → ∃ e ∈ E, e ∉ F ∧ 1 ≤ 2*x e

omit [Fintype A] in
theorem loop_succ (es : List A) (test : Probe A) (B r : ℕ) :
    loop es test B (r+1) = round es test (loop es test B r) (B+r) := rfl

omit [Fintype A] in
theorem loop_budget (h : Accurate es.toFinset C k w H test) (B r : ℕ) :
    loop es test B r ⊆ es.toFinset ∧ H*paid w (loop es test B r) ≤ B+r := by
  induction r with
  | zero => simp [loop,paid]
  | succ r ih =>
    rw [loop_succ,round]
    cases hp : pick es test (loop es test B r) (B+r) with
    | none => exact ⟨ih.1,ih.2.trans (Nat.le_succ _)⟩
    | some e =>
      obtain ⟨hs,_,x,hx,hc⟩ := accepted h ih.1 hp
      exact ⟨hs,Nat.cast_le.mp ((cost_nonneg hx).trans hc)⟩

theorem enough (h : Accurate es.toFinset C k w H test) (pg : Progress es.toFinset C k)
    (hf : F ⊆ es.toFinset) (hn : ¬ Covers C k F) {x : A → ℚ} (hx : Feasible C k F x)
    {T : ℕ} (hb : cost es.toFinset w H F x ≤ T) :
    ∃ e, pick es test F T = some e := by
  obtain ⟨v,hv,hc,he⟩ := affordable_vertex hx es.toFinset (rates w H)
  obtain ⟨e,hm,hn',hh⟩ := pg F hf v hv he hn
  have hs := h.yes F hf e hm hn' T
    ⟨v,hv,hh,by unfold cost at *; linarith⟩
  cases hp : pick es test F T with
  | some f => exact ⟨f,rfl⟩
  | none =>
    unfold pick at hp
    exact False.elim (List.find?_eq_none.mp hp e (List.mem_toFinset.mp hm) (by simp [hn',hs]))

omit [Fintype A] in
theorem cover_mono (hc : Covers C k F) (hf : F ⊆ R) : Covers C k R :=
  fun D hD => (hc D hD).trans (card_le_card (inter_subset_inter Subset.rfl hf))

theorem contingent (h : Accurate es.toFinset C k w H test) (pg : Progress es.toFinset C k)
    {B : ℕ} {x : A → ℚ} (hx : Feasible C k ∅ x)
    (hb : cost es.toFinset w H ∅ x ≤ B) (r : ℕ) :
    let F := loop es test B r
    ¬ Covers C k F → r ≤ F.card ∧ ∃ y, Feasible C k F y ∧ cost es.toFinset w H F y ≤ ↑(B+r) := by
  induction r with
  | zero => exact fun _ => ⟨Nat.zero_le _,x,hx,hb⟩
  | succ r ih =>
    let F := loop es test B r
    dsimp only
    rw [loop_succ]
    intro hn
    have hf := (loop_budget h B r).1
    have hs : F ⊆ round es test F (B+r) := by
      unfold round
      split
      · exact Subset.rfl
      · exact subset_insert _ _
    have hnot : ¬ Covers C k F := fun hc => hn (cover_mono hc hs)
    obtain ⟨hl,y,hy,hm⟩ := ih hnot
    obtain ⟨e,hpick⟩ := enough h pg hf hnot hy hm
    obtain ⟨_,hcard,hpaid⟩ := accepted h hf hpick
    rw [round,hpick]
    exact ⟨hcard.symm ▸ Nat.succ_le_succ hl,hpaid⟩

theorem loop_covers (h : Accurate es.toFinset C k w H test) (pg : Progress es.toFinset C k)
    (hr : R ⊆ es.toFinset) (hc : Covers C k R)
    {b : ℕ} (hb : 2*paid w R ≤ b) :
    Covers C k (loop es test (H*b) es.length) := by
  have hh : cost es.toFinset w H ∅ (bit R) ≤ ↑(H*b) := by
    rw [bit_budget hr]
    exact Nat.cast_le.mpr (Nat.mul_le_mul_left _ hb)
  by_contra hn
  have ha := (contingent h pg (bit_feasible hc) hh es.length hn).1
  have he := eq_of_subset_of_card_le (loop_budget h (H*b) es.length).1
    ((List.toFinset_card_le _).trans ha)
  exact hn (he.symm ▸ cover_mono hc hr)

def attempt (es : List A) (test : Probe A) (b : ℕ) :=
  loop es test ((es.length+1)*b) es.length

omit [Fintype A] in
theorem attempt_cost (h : Accurate es.toFinset C k w (es.length+1) test) (b : ℕ) :
    paid w (attempt es test b) ≤ b := by
  have ht : (es.length+1) * paid w (attempt es test b) ≤
      (es.length+1)*b + es.length := (loop_budget h ((es.length+1)*b) es.length).2
  by_contra! hn
  have he := Nat.mul_le_mul_left (es.length+1) hn
  rw [Nat.mul_succ] at he
  omega

end LightEFTSpanners.SeedBudget
