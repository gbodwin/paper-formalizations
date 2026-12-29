import PublicGoods.SelectIndex
set_option autoImplicit false
noncomputable section
open Set
namespace PublicGoods.Economy
variable {ι : Type} [Fintype ι] [Nonempty ι]
/-- The objective value is itself the first primal coordinate. -/
def Hypo (E : Economy ι) (a t : Vec ι) :=
  {w : ℝ × Vec ι | w.2 ∈ Icc 0 a ∧ w.1 ≤ E.gain t w.2}

theorem hypo_convex (E : Economy ι) (t : Vec ι) {a : Vec ι} (ha : a ∈ Box) :
    Convex ℝ (E.Hypo a t) := by
  rintro ⟨r,x⟩ ⟨hx,hr⟩ ⟨s,y⟩ ⟨hy,hs⟩ c d hc hd he
  refine ⟨(convex_Icc _ _) hx hy hc hd he,?_⟩
  exact (add_le_add (mul_le_mul_of_nonneg_left hr hc) (mul_le_mul_of_nonneg_left hs hd)).trans
    ((E.gain_concave t ha).2 hx hy hc hd he)

theorem hypo_iff {E : Economy ι} {a t x : Vec ι} {r : ℝ} :
    ((r,x) ∈ E.Hypo a t ∧ IsMaxOn Prod.fst (E.Hypo a t) (r,x)) ↔
      E.Opt a t x ∧ r = E.gain t x := by
  constructor
  · rintro ⟨⟨hx,hr⟩,hm⟩
    have hb (y) (hy : y ∈ Icc 0 a) : E.gain t y ≤ r :=
      hm (show (E.gain t y,y) ∈ E.Hypo a t from ⟨hy,le_rfl⟩)
    exact ⟨⟨hx,fun _ hy => (hb _ hy).trans hr⟩,le_antisymm hr (hb _ hx)⟩
  rintro ⟨h,rfl⟩
  exact ⟨⟨h.1,le_rfl⟩,fun _ hw => hw.2.trans (h.2 hw.1)⟩

end PublicGoods.Economy
namespace PublicGoods.Scale
open Economy
variable {ι : Type} [Fintype ι]

def gainPoint [Nonempty ι] (O : Oracle) (E : Economy ι) (c t : Vec ι) (hc : c ∈ Box) :
    {p : ℝ × Vec ι // E.Opt c t p.2 ∧ p.1 = E.gain t p.2} := by
  have hv := E.hypo_convex t hc
  have he : ∃ p ∈ E.Hypo c t, IsMaxOn Prod.fst (E.Hypo c t) p := by
    obtain ⟨x,hx⟩ := E.program3 t hc
    exact ⟨(E.gain t x,x),hypo_iff.mpr ⟨hx,rfl⟩⟩
  let p := O.solve _ Prod.fst hv ⟨hv,fun _ _ _ _ _ _ _ _ _ => le_rfl⟩ he
  exact ⟨p.val,hypo_iff.mp p.prop⟩

def matrix (O : Oracle) (E : Economy ι) {x : Vec ι} (hx : x ∈ Box) :
    {r // Batch E x r} := by
  have hv := product_program E hx
  have he : ∃ r ∈ Icc 0 1, IsMaxOn (-(total E x)) (Icc 0 1) r := by
    obtain ⟨r,hr,hm⟩ := hv.2
    exact ⟨r,hr,fun z hz => show -total E x z ≤ -total E x r from neg_le_neg (show total E x r ≤ total E x z from hm hz)⟩
  let r := O.solve _ _ hv.1.1 hv.1.neg he
  exact ⟨r.val,r.prop.1,fun z hz => show total E x r.val ≤ total E x z from neg_le_neg_iff.mp (show -total E x z ≤ -total E x r.val from r.prop.2 hz)⟩

def logPoint [Nonempty ι] (O : Oracle) (E : Economy ι) {x : Vec ι} {d : ℝ}
    (hx : x ∈ Box) (hd : 0 < d) (h1 : d ≤ 1) : {z // Best E x d z} :=
  let h := program E hx hd h1
  O.solve _ _ h.1.1 h.1 h.2

/- The solver can impose the lower bound without ever evaluating log d. -/
omit [Fintype ι] in
theorem exp_window {d : ℝ} (hd : 0 < d) (z : Vec ι) :
    z ∈ window ι d ↔ z ≤ 0 ∧ ∀ i, d ≤ Real.exp (z i) := by
  exact ⟨fun h => ⟨h.2,fun i => (levels hd h i).1⟩,fun h =>
    ⟨fun i => (Real.log_le_iff_le_exp hd).mpr (h.2 i),h.1⟩⟩

/-- Resource events. The scalar LP and label LP always return a real in slot zero.
The others leave an answer in solver memory until its last consumer. -/
inductive Op where
  | floor | gain | pricesFreeBatch | logRows | tie
  | branch | append | halve | jump | tick | halt
deriving DecidableEq

def Op.requests : Op → ℕ
  | .floor | .gain | .pricesFreeBatch | .logRows | .tie => 1
  | _ => 0

def calls (ops : List Op) := (ops.map Op.requests).sum

def Short (E : Economy ι) (c t f : Vec ι) : Option ℝ → Prop
  | none => ∃ y ∈ Icc 0 c, ∀ i, t i < E.u y i
  | some l => ∃ k, l = f k ∧ ∀ b, E.Possible c t b → b k = 0

def turn [Nonempty ι] (O : Oracle) (E : Economy ι) (c t f : Vec ι)
    (hc : c ∈ Box) (ht : E.u c ≤ t) :
    {s : Option ℝ × List Op // Short E c t f s.1 ∧ calls s.2 ≤ 7 ∧ s.2.length ≤ 10} := by
  let g := gainPoint O E c t hc
  let x := g.val.2
  by_cases h : 0 < g.val.1
  · have hg : 0 < E.gain t x := g.prop.2 ▸ h
    exact ⟨(none,[.gain,.branch]),⟨x,g.prop.1.1,fun i => sub_pos.mp (gain_lt.mp hg i)⟩,
      by decide,by decide⟩
  have hn : E.gain t x ≤ 0 := g.prop.2 ▸ le_of_not_gt h
  have hx : x ∈ Box := ⟨g.prop.1.1.1,g.prop.1.1.2.trans hc.2⟩
  let u := least O x
  by_cases hz : 0 < u.val
  · have hp : ∀ i, 0 < x i := fun i => hz.trans_le (u.prop.1 i)
    let r := matrix O E hx
    let m := least O (charges E x r.val)
    have hd := delta hx hp r.prop m.prop
    let z := logPoint O E hx hd.1 hd.2
    let q := least O (-z.val)
    let l := label O f q.prop
    refine ⟨(some l.val,[.gain,.branch,.floor,.branch,.pricesFreeBatch,.floor,.halve,
      .logRows,.floor,.tie]),?_,by simp [calls,Op.requests],by simp⟩
    obtain ⟨k,he,hk⟩ := l.prop
    exact ⟨k,he,fun _ hb => calibrated hc ht g.prop.1 hn hp r.prop m.prop z.prop k
      (fun j => neg_le_neg_iff.mp (hk.le.trans (q.prop.1 j))) hb⟩
  let l := label O f u.prop
  refine ⟨(some l.val,[.gain,.branch,.floor,.branch,.tie]),?_,by simp [calls,Op.requests],by simp⟩
  obtain ⟨k,he,hk⟩ := l.prop
  exact ⟨k,he,fun _ hb => le_antisymm (((lemma19 hc g.prop.1 hn hb.1 hb.2) k).trans
    (hk.le.trans (le_of_not_gt hz))) (hb.1.1 k)⟩

end PublicGoods.Scale
