import Outer.Interior
import Weak.Charge
import Weak.Duration

/-! Corrected witness statements for 2604.03412v3. No change to the transition law. -/
namespace Directed.Accepted
open Finset Adaptive Source Witness
variable {V : Type} [Fintype V] [LinearOrder V] {G : V → V → Prop} [DecidableRel G]
  {P : Finset (Pair V)} {U X : Finset V} {w y : Weights V} {A B L ρ : ℝ}

theorem restored (X : Finset V) (s t : V) :
    univ \ (X \ {s,t}) = insert s (insert t (univ \ X)) := by
  ext x
  simp
  tauto

omit [DecidableRel G] in
theorem endpoints (s t : V) :
    Can G (univ \ X) s t ↔ Rel G (univ \ (X \ {s,t})) s t := by
  rw [restored]
  exact Outer.restore

/-- Use exactly G minus (X minus {s,t}) for the underlying route.
The witness record still consists of active, internal vertices. -/
theorem lemma18 (v : OK G P (univ \ X) w B) (hb : 0 ≤ B) (ha : 1 ≤ A)
    (hl : 32*A ≤ L) (cap : B ≤ A/L) (m : Min G P (univ \ X) B y)
    (stay : W P (univ \ X) w ≤ ρ * W P (univ \ X) y) (hr : 0 ≤ ρ) :
    ∃ (k : ℕ) (T : ↥P → Finset (Tile V k)), 0<k ∧
      L ≤ 32*A*(4*(k:ℝ)-1) ∧ 4*(k:ℝ)-1 ≤ L ∧
      (∀ j : ↥P, Records G (univ \ X) j.val.1 j.val.2 (dist G w j.val) (1/L) (T j)) ∧
      W P (univ \ X) w ≤ 8*ρ*A*Fintype.card (Σ j, ↥(T j)) ∧
      (0 < W P (univ \ X) w → Nonempty (Σ j, ↥(T j))) ∧
      ∀ j : ↥P, ∀ q ∈ T j,
        Rel G (univ \ (X \ {j.val.1,j.val.2})) j.val.1 j.val.2 ∧
        q.used ⊆ univ \ X ∧ j.val.1 ∉ q.used ∧ j.val.2 ∉ q.used := by
  obtain ⟨k,T,h,s,t,r,u⟩ := Source.lemma18 v hb ha hl cap m stay hr
  refine ⟨k,T,h,s,t,r,u,?_,?_⟩
  · intro p
    apply Fintype.card_pos_iff.mp
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,Nat.cast_zero,mul_zero] at u
    exact p.not_ge u
  intro j q e
  rw [restored]
  exact Outer.interior ((r j).2 q e)

/-- The reachable pair is only needed at positive current mass. -/
theorem lemma17 (v : OK G P U w B) (hb : 0 ≤ B) (ha : 1 ≤ A)
    (hl : 32*A ≤ L) (hi : L ≤ Fintype.card V) (big : (Fintype.card V:ℝ) ≤ L^3)
    (cap : B ≤ A/L) (m : Min G P U B y)
    (stay : W P U w ≤ ρ * W P U y) (hr : 0 ≤ ρ) (pos : 0 < W P U w) :
    let n := Fintype.card V
    ∃ a b, Rel G U a b ∧ (W P U w)^2*L^3 ≤
      (n:ℝ)^3*(multiplier n A ρ*Q P (dist G w) (a,b))^2 :=
  Source.lemma17 v hb ha hl hi big cap m stay hr pos

omit [Fintype V] [LinearOrder V] [DecidableRel G] in
theorem zero_entry (v : OK G P U w B) (e : W P U w = 0) {j : Pair V} (a : j ∈ P)
    {x : V} (b : x ∈ U) : w j x = 0 := by
  have nn := fun i hi => sum_nonneg (s:=U) (fun z _ => v.nn ⟨i,hi⟩ z)
  exact le_antisymm (((single_le_sum (f:=w j) (fun i _ => v.nn ⟨j,a⟩ i) b).trans
    (single_le_sum (f:=fun i => ∑ z ∈ U, w i z) nn a)).trans_eq e) (v.nn ⟨j,a⟩ x)

omit [Fintype V] [LinearOrder V] [DecidableRel G] in
theorem no_hit (v : OK G P U w B) (e : W P U w = 0) {j : Pair V} (a : j ∈ P)
    (d : V → ℝ) (t : ℝ) :
    hit U (w j) d t = ∅ ∧ Fair.closed U (w j) d t ⊆ U.filter (fun x => t = d x) := by
  constructor
  · apply eq_empty_of_forall_notMem
    intro x h
    obtain ⟨hx,p,q⟩ := mem_filter.mp h
    rw [zero_entry v e a hx,add_zero] at q
    exact q.not_ge p
  intro x h
  obtain ⟨hx,p,q⟩ := mem_filter.mp h
  rw [zero_entry v e a hx,add_zero] at q
  exact mem_filter.mpr ⟨hx,le_antisymm q p⟩

/-- Finite level law, every suffix tape. The loop can still run for all remaining demands. -/
theorem zero_epoch {p : Law (Finset V)} (r : Run G ρ P U w B p)
    (v : OK G P U w B) (pos : 0 < ρ) (e : W P U w = 0) :
    (∀ i : p.I, Grid.Same G ρ w B P U P.card (p.out i)) ∧
    (∀ i : p.I, p.out i = U) ∧ p.mean (fun Z => ((U \ Z).card:ℝ)) = 0 := by
  have unchanged : ∀ i : p.I, p.out i = U := by
    induction r with
    | done => exact fun _ => rfl
    | @draw P U w B z b update t q _ ih =>
      cases update with
      | adopt y lt => exact (lt.not_ge (e.trans_le (mul_nonneg pos.le (W_nn y.valid)))).elim
      | stay m gate =>
        intro i
        let x := t.law.out i.1
        have h : rem U w (dist G w) x = U := by
          unfold rem Adaptive.loss
          rw [(no_hit v e (t.drawn i.1).1 _ _).1,sdiff_empty]
        have ok := v.shrink (erase_subset x.1 P) (sdiff_subset (t:=Adaptive.loss U w (dist G w) x))
        have eq := le_antisymm ((W_mono v (erase_subset x.1 P)
          (sdiff_subset (t:=Adaptive.loss U w (dist G w) x))).trans_eq e) (W_nn ok)
        exact (ih i.1 ok eq i.2).trans h
  exact ⟨Grid.allStay r v pos e,unchanged,by simp [Law.mean,unchanged]⟩

theorem zero_prefix {u : Maker.Family V} {b : ℚ} (v : OK G P U (Maker.real u) b)
    (e : W P U (Maker.real u) = 0) (keep : Ties.Continue V) (log : Ties.Log V) (k : ℕ) :
    (Direct.prefixCost G u keep k log P U).val Adaptive.bill ≤ Adaptive.bill U := by
  simpa [e] using (Direct.lemma14 v keep log k).2.2
end Directed.Accepted
