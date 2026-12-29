import PublicGoods.Transport
set_option autoImplicit false
noncomputable section
open Set
open scoped Classical
namespace PublicGoods.Economy.Transport
variable {ι : Type} [Fintype ι] {E : Economy ι} {a : Vec ι}

def rounds (ha : a ∈ Box) (hz : E.u 0 ≤ E.u a) (k : ℕ) :
    ∀ (S : Finset ι), S.Nonempty → S.card ≤ k → E.Survive a S →
      Plan (E.Core a) (3*k) (5*k+1) (traffic (Fintype.card ι) k) := by
  induction k with
  | zero =>
    intro S hn hk _
    exact False.elim ((Finset.card_pos.mpr hn).not_ge hk)
  | succ k ih =>
    intro S hn hk hs
    haveI : Nonempty S := hn.to_subtype
    let F := E.project S
    let c := restrict S a
    let t := restrict S (E.u a)
    let n := Fintype.card ι
    have hc := restrict_box S ha
    have hm : Fintype.card S ≤ k+1 := by simpa using hk
    have hm2 : (Fintype.card S)^2 ≤ (k+1)^2 := Nat.pow_le_pow_left hm _
    refine (Plan.ask (q := 3*k+2) (t := 5*k+5)
      (w := traffic n k + (n+1) + (Fintype.card S)^2) (.gain F c t hc)
      (fun g => ?_)).relax (by omega) (by omega) ?_
    · refine Plan.test 0 g.value (fun h => ?_) (fun h => ?_)
      · have hl := pad_le S ha.1 g.opt.1
        have hb : E.Blocks a (S : Set ι) (pad S g.x) :=
          ⟨hn,⟨hl.1,hl.2.trans ha.2⟩,pad_sup S g.x,
            fun i hi => sub_pos.mp (gain_lt.mp (h.trans_eq g.eq) ⟨i,hi⟩)⟩
        exact (Plan.no (fun hcore => hcore _ _ hb)).relax (by omega) (by omega) (Nat.zero_le _)
      have hg : F.gain t g.x ≤ 0 := g.eq.ge.trans (le_of_not_gt h)
      have hx : g.x ∈ Box := ⟨g.opt.1.1,g.opt.1.2.trans hc.2⟩
      have hn' := (lemma18 hc (E.project_bound S ha) g.opt hg).2
      refine Plan.ask (w := traffic n k + (n+1)) (.prices F g.x hx hn') fun p => ?_
      refine Plan.ask (w := traffic n k) (.residual S g.x p.val hx.1) fun r => ?_
      have step := pack_progress ha hs g.opt hg (multiplier_price p.prop) r
      have hs' := step.1
      have hcard := step.2.1
      have he := step.2.2
      refine Plan.test 0 r.val.1 (fun hr => ih _ (he.mpr hr) (by omega) hs') (fun hr => ?_)
      exact (Plan.yes (none_left hz (fun h => hr (he.mp h)) hs')).relax
        (Nat.zero_le _) (by omega) (Nat.zero_le _)
    · change traffic n k + (n+1) + (Fintype.card S)^2 + (Fintype.card S+1) ≤ traffic n (k+1)
      rw [traffic]
      omega

variable [Nonempty ι]

def controller (E : Economy ι) (a : Vec ι) (ha : a ∈ Box) :
    let n := Fintype.card ι
    Plan (E.Core a) (3*n+2) (5*n+5) (traffic n n + (n+1) + 1) := by
  let n := Fintype.card ι
  refine Plan.ask (w := traffic n n + (n+1)) (.floor (E.u a - E.u 0)) fun z => ?_
  refine Plan.test z.val 0 (fun h => ?_) (fun h => ?_)
  · apply Plan.relax (Plan.no ?_) (by omega) (by omega) (Nat.zero_le _)
    intro hc
    exact h.not_ge (z.prop.2 (show (0:ℝ) ∈ FloorLP (E.u a-E.u 0) from
      fun i => sub_nonneg.mpr (hc.ir.zero.2 i)))
  have hz : E.u 0 ≤ E.u a := fun i => sub_nonneg.mp ((le_of_not_gt h).trans (z.prop.1 i))
  refine Plan.ask (w := traffic n n) (.gain E 1 (E.u a) ⟨zero_le_one,le_rfl⟩) fun g => ?_
  refine Plan.test 0 g.value (fun h' => ?_) (fun h' => ?_)
  · exact (Plan.no (fun hc => hc.weak _ g.opt.1
      (fun i => sub_pos.mp (gain_lt.mp (h'.trans_eq g.eq) i)))).relax
      (Nat.zero_le _) (by omega) (Nat.zero_le _)
  have hw : E.WeakPareto a := by
    intro b hb hi
    exact h' (((gain_lt.mpr (fun i => sub_pos.mpr (hi i))).trans_le
      (show E.gain (E.u a) b ≤ E.gain (E.u a) g.x from g.opt.2 hb)).trans_eq g.eq.symm)
  exact rounds ha hz n _ Finset.univ_nonempty (Finset.card_univ.le) (survive_all ha hw)

def decideCore (o : Backend) (E : Economy ι) (a : Vec ι) (ha : a ∈ Box) :=
  (controller E a ha).code.run o

theorem batch_bound (o : Backend) (E : Economy ι) (a : Vec ι) (ha : a ∈ Box) :
    let r := decideCore o E a ha
    let n := Fintype.card ι
    (r.answer = true ↔ E.Core a) ∧ r.calls ≤ 3*n+2 ∧ r.instructions ≤ 5*n+5 ∧
    r.payload.length = r.words ∧ 3*r.words ≤ n^3 + 6*n^2 + 11*n + 6 := by
  obtain ⟨h,hq,ht,hw,he⟩ := (controller E a ha).valid o
  refine ⟨h,hq,ht,he,?_⟩
  apply (Nat.mul_le_mul_left 3 hw).trans
  rw [mul_add,mul_add,traffic_exact]
  exact le_of_eq (by ring)
end PublicGoods.Economy.Transport

