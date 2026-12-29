import PublicGoods.Projection
set_option autoImplicit false
noncomputable section
open Set
open scoped Classical
namespace PublicGoods.Economy
variable {ι : Type} [Fintype ι]

inductive Verdict (E : Economy ι) (a : Vec ι) where
  | yes (stable : E.Core a)
  | no (C : Set ι) (b : Vec ι) (deviation : E.Blocks a C b)

structure Run (E : Economy ι) (a : Vec ι) (budget : ℕ) where
  verdict : E.Verdict a
  calls : ℕ
  bound : calls ≤ budget

def Survive (E : Economy ι) (a : Vec ι) (S : Finset ι) :=
  ∀ C b, E.Blocks a C b → E.Possible a (E.u a) b ∧ Supported (S : Set ι) b

theorem after_delete {E : Economy ι} {a : Vec ι} {S : Finset ι} (h : E.Survive a S)
    (i : S) (hs : ∀ b, (E.project S).Possible (restrict S a) (restrict S (E.u a)) b →
       b i = 0) : E.Survive a (S.erase i.val) := by
  intro C b hb
  obtain ⟨hg,hsup⟩ := h C b hb
  refine ⟨hg, ?_⟩
  intro j hj
  by_cases he : j = i.val
  · subst j; exact hs _ (project_possible S hg hsup)
  exact hsup j (fun hh => hj (Finset.mem_erase.mpr ⟨he,hh⟩))

theorem none_left {E : Economy ι} {a : Vec ι} (hz : E.u 0 ≤ E.u a)
    {S : Finset ι} (he : ¬ S.Nonempty) (h : E.Survive a S) : E.Core a := by
  intro C b hb
  have h0 : b = 0 := funext fun i => (h C b hb).2 i (fun hi => he ⟨i,hi⟩)
  obtain ⟨i,hi⟩ := hb.1
  subst b
  exact (hb.2.2.2 i hi).not_ge (hz i)

def loop (O : Oracle) (E : Economy ι) (a : Vec ι) (ha : a ∈ Box) (hz : E.u 0 ≤ E.u a)
    (S : Finset ι) (h : E.Survive a S) : E.Run a (3 * S.card) := by
  by_cases hn : S.Nonempty
  · haveI : Nonempty S := hn.to_subtype
    have hc : 0 < S.card := Finset.card_pos.mpr hn
    cases step O (E.project S) _ _ (restrict_box S ha) (E.project_bound S ha) with
    | found b hb hg =>
      have hl := pad_le S ha.1 hb
      have hd : E.Blocks a (S : Set ι) (pad S b) :=
        ⟨hn,⟨hl.1,hl.2.trans ha.2⟩,pad_sup S b,fun i hi => hg ⟨i,hi⟩⟩
      exact ⟨.no _ _ hd,1,by omega⟩
    | drop i q hq hs =>
      let next := loop O E a ha hz (S.erase i.val) (after_delete h i hs)
      refine ⟨next.verdict,q + next.calls,?_⟩
      have hb := next.bound
      have he := Finset.card_erase_of_mem i.prop
      omega
  exact ⟨.yes (none_left hz hn h),0,Nat.zero_le _⟩
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem i.prop

theorem survive_all {E : Economy ι} {a : Vec ι} (ha : a ∈ Box) (hw : E.WeakPareto a) :
    E.Survive a Finset.univ := by
  intro C b hb
  refine ⟨⟨⟨hb.2.1.1,(lemma10 ha hw hb).le⟩,?_⟩, by simp [Supported]⟩
  intro i hi
  apply hb.2.2.2
  exact of_not_not fun hn => hi.ne (hb.2.2.1 i hn).symm

/-- Exact oracle tester. Preprocess with a full-cube maximin query,
then eliminate one coordinate per unsuccessful round. -/
def tester [Nonempty ι] (O : Oracle) (E : Economy ι) (a : Vec ι) (ha : a ∈ Box) :
    E.Run a (3 * Fintype.card ι + 1) := by
  by_cases hz : E.u 0 ≤ E.u a
  · let x := maximize O E 1 (E.u a) ⟨zero_le_one,le_rfl⟩
    by_cases hg : 0 < E.gain (E.u a) x.val
    · exact ⟨.no univ x.val ⟨univ_nonempty,x.prop.1,by simp [Supported],
        fun i _ => sub_pos.mp (gain_lt.mp hg i)⟩,1,by omega⟩
    have hw : E.WeakPareto a := by
      intro y hy hi
      exact hg ((gain_lt.mpr (fun i => sub_pos.mpr (hi i))).trans_le
        (show E.gain (E.u a) y ≤ E.gain (E.u a) x.val from x.prop.2 hy))
    let r := loop O E a ha hz Finset.univ (survive_all ha hw)
    exact ⟨r.verdict,r.calls + 1,Nat.add_le_add_right r.bound 1⟩
  have hn := not_forall.mp (show ¬ ∀ i, E.u 0 i ≤ E.u a i from hz)
  exact ⟨.no {hn.choose} 0 ⟨singleton_nonempty _,zero_box,fun _ _ => rfl,
    by simpa using lt_of_not_ge hn.choose_spec⟩,0,Nat.zero_le _⟩

def Verdict.accept {E : Economy ι} {a : Vec ι} : E.Verdict a → Bool
  | .yes _ => true
  | .no _ _ _ => false

theorem verdict_correct {E : Economy ι} {a : Vec ι} (v : E.Verdict a) :
    v.accept = true ↔ E.Core a := by
  cases v with
  | yes h => exact iff_of_true rfl h
  | no C b h => exact iff_of_false (by simp [Verdict.accept]) (fun hc => hc C b h)

theorem theorem17 [Nonempty ι] (O : Oracle) (E : Economy ι) (a : Vec ι) (ha : a ∈ Box) :
    let r := tester O E a ha
    (r.verdict.accept = true ↔ E.Core a) ∧ r.calls ≤ 3 * Fintype.card ι + 1 :=
  ⟨verdict_correct _,(tester O E a ha).bound⟩

end PublicGoods.Economy
