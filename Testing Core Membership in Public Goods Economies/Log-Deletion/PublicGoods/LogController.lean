import PublicGoods.PrimalOps
set_option autoImplicit false
noncomputable section
open Set
open scoped Classical
namespace PublicGoods.Scale
open Economy
variable {ι : Type} [Fintype ι] {a : Vec ι}
def active (f : Vec ι) (del : List ℝ) := Finset.univ.filter fun i => f i ∉ del

theorem erase_eq {f : Vec ι} (hf : Function.Injective f) (del : List ℝ)
    (i : active f del) : active f (f i.val :: del) = (active f del).erase i.val := by
  ext j
  simp [active,hf.eq_iff]

theorem calls_append (s t : List Op) : calls (s++t) = calls s + calls t := by
  simp [calls]

/-- Trace is a proof record. del is a stack of original real labels.
active is its interpretation inside the projected optimization templates. -/
structure Run (E : Economy ι) (a : Vec ι) (n : ℕ) where
  answer : Bool
  ops : List Op
  correct : answer = true ↔ E.Core a
  queries : calls ops ≤ 7*n
  bound : ops.length ≤ 14*n+2

def loop (O : Oracle) (E : Economy ι) (ha : a ∈ Box) (f : Vec ι)
    (hf : Function.Injective f) (hz : E.u 0 ≤ E.u a) (n : ℕ) (del : List ℝ)
    (hc : (active f del).card = n) (hs : E.Survive a (active f del)) : Run E a n := by
  induction n generalizing del with
  | zero =>
    have he : ¬ (active f del).Nonempty := fun h => by
      have := Finset.card_pos.mpr h;omega
    exact ⟨true,[.branch,.halt],iff_of_true rfl (none_left hz he hs),by decide,by decide⟩
  | succ n ih =>
    let S := active f del
    have hn : S.Nonempty := Finset.card_pos.mp (by change 0 < (active f del).card;omega)
    haveI : Nonempty S := hn.to_subtype
    let out := turn O (E.project S) (restrict S a) (restrict S (E.u a)) (restrict S f)
      (restrict_box S ha) (E.project_bound S ha)
    have step := out.prop.1
    have cost := out.prop.2.1
    have len := out.prop.2.2
    cases eq : out.val.1 with
    | none =>
      rw [eq] at step
      have no : ¬ E.Core a := by
        obtain ⟨b,hb,hg⟩ := step
        have hl := pad_le S ha.1 hb
        exact fun h => h (S : Set ι) (pad S b)
          ⟨hn,⟨hl.1,hl.2.trans ha.2⟩,pad_sup S b,fun j hj => hg ⟨j,hj⟩⟩
      refine ⟨false,.branch :: (out.val.2 ++ [.halt]),iff_of_false (by decide) no,?_,?_⟩
      · change calls ([.branch] ++ (out.val.2 ++ [.halt])) ≤ _
        rw [calls_append,calls_append]
        rw [show calls [.branch] = 0 by decide,show calls [.halt] = 0 by decide]
        omega
      simp only [List.length_cons,List.length_append,List.length_nil];omega
    | some l =>
      rw [eq] at step
      have ht : (active f (l::del)).card = n ∧ E.Survive a (active f (l::del)) := by
        obtain ⟨i,he,hd⟩ := step
        change l = f i.val at he
        rw [he,erase_eq hf del i]
        exact ⟨by rw [Finset.card_erase_of_mem i.prop,hc];omega,after_delete hs i hd⟩
      let r := ih (l::del) ht.1 ht.2
      refine ⟨r.answer,.branch :: (out.val.2 ++ [.append,.tick,.jump] ++ r.ops),r.correct,?_,?_⟩
      · change calls ([.branch] ++ (out.val.2 ++ [.append,.tick,.jump] ++ r.ops)) ≤ _
        rw [calls_append,calls_append,calls_append]
        rw [show calls [.branch] = 0 by decide,show calls [.append,.tick,.jump] = 0 by decide]
        have := r.queries
        omega
      simp only [List.length_cons,List.length_append,List.length_nil]
      have := r.bound
      omega

structure Result (E : Economy ι) (a : Vec ι) where
  answer : Bool
  ops : List Op
  correct : answer = true ↔ E.Core a
  queries : calls ops ≤ 7*Fintype.card ι + 2
  bound : ops.length ≤ 14*Fintype.card ι + 6

def test [Nonempty ι] (O : Oracle) (E : Economy ι) (ha : a ∈ Box) (f : Vec ι)
    (hf : Function.Injective f) : Result E a := by
  let g := least O (E.u a - E.u 0)
  by_cases h : g.val < 0
  · have no : ¬ E.Core a := by
      obtain ⟨i,hi⟩ := g.prop.2
      exact fun hs => h.not_ge ((sub_nonneg.mpr (hs.ir.zero.2 i)).trans hi.ge)
    exact ⟨false,[.floor,.branch,.halt],iff_of_false (by decide) no,by
      rw [show calls [.floor,.branch,.halt] = 1 by decide];omega,by simp⟩
  have hz : E.u 0 ≤ E.u a := fun i => sub_nonneg.mp ((le_of_not_gt h).trans (g.prop.1 i))
  let x := gainPoint O E 1 (E.u a) ⟨zero_le_one,le_rfl⟩
  by_cases hh : 0 < x.val.1
  · have no : ¬ E.Core a := by
      have hp : 0 < E.gain (E.u a) x.val.2 := x.prop.2 ▸ hh
      exact fun hs => hs.weak _ x.prop.1.1 (fun i => sub_pos.mp (gain_lt.mp hp i))
    exact ⟨false,[.floor,.branch,.gain,.branch,.halt],iff_of_false (by decide) no,by
      rw [show calls [.floor,.branch,.gain,.branch,.halt] = 2 by decide];omega,by simp⟩
  have hw : E.WeakPareto a := by
    intro y hy hi
    rw [x.prop.2] at hh
    exact hh ((gain_lt.mpr fun i => sub_pos.mpr (hi i)).trans_le
      (show E.gain (E.u a) y ≤ E.gain (E.u a) x.val.2 from x.prop.1.2 hy))
  have he : active f [] = Finset.univ := by simp [active]
  let r := loop O E ha f hf hz (Fintype.card ι) [] (by rw [he,Finset.card_univ])
    (by rw [he];exact survive_all ha hw)
  refine ⟨r.answer,[.floor,.branch,.gain,.branch] ++ r.ops,r.correct,?_,?_⟩
  · rw [calls_append,show calls [.floor,.branch,.gain,.branch] = 2 by decide]
    have := r.queries;omega
  simp only [List.length_append,List.length_cons,List.length_nil]
  have := r.bound;omega
end PublicGoods.Scale
