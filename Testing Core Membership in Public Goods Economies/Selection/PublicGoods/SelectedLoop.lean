import PublicGoods.Greatest
set_option autoImplicit false
noncomputable section
open Set
open scoped Classical
namespace PublicGoods.Economy
variable {ι : Type} [Fintype ι] {E : Economy ι} {a t x : Vec ι}

/-- Cost includes both optimizations used to select the greatest maximizer. -/
inductive Cut (E : Economy ι) (x : Vec ι) (i : ι) : ℕ → Prop where
  | zero (hz : x i = 0) : Cut E x i 2
  | priced (hx : ∀ j, 0 < x j) (p : Price ι) (hp : p ∈ E.Prices x) (v : Vec ι)
      (hv : v ∈ LP x p 0) (hm : IsMaxOn mass (LP x p 0) v) (hi : v i = x i) :
      Cut E x i 4

theorem cut_exists [Nonempty ι] (O : Oracle) (ha : a ∈ Box) (h : E.Greatest a t x) :
    ∃ i q, E.Cut x i q := by
  by_cases hz : ∃ i, x i = 0
  · exact ⟨hz.choose,2,.zero hz.choose_spec⟩
  have hx : ∀ i, 0 < x i :=
    fun i => lt_of_le_of_ne (h.1.1.1 i) (fun hi => hz ⟨i,hi.symm⟩)
  have hn : ∀ y ∈ Icc 0 x, ¬ ∀ i, E.u x i < E.u y i := by
    intro y hy hg
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact h.box_pareto ha y ⟨hy.1,hy.2.trans h.1.1.2⟩
      ⟨fun j => (hg j).le, fun he => (hg i).not_ge (he i)⟩
  let p := priceQuery O E x (h.1.box ha) hn
  have hne : (LP x p.val 0).Nonempty := (hit_exists p.prop hx).imp fun _ h' => h'.1
  let v := linearQuery O x p.val hne
  obtain ⟨i,hi⟩ := lp_optimal_hits p.prop hx v.prop.1 v.prop.2
  exact ⟨i,4,.priced hx p.val p.prop v.val v.prop.1 v.prop.2 hi⟩

theorem Cut.safe [Nonempty ι] {i : ι} {q : ℕ} (hc : E.Cut x i q)
    (ha : a ∈ Box) (ht : E.u a ≤ t) (h : E.Greatest a t x) (hn : E.gain t x ≤ 0) :
    q ≤ 4 ∧ ∀ b, E.Possible a t b → b i = 0 := by
  cases hc with
  | zero hz =>
    exact ⟨by decide,fun b hb => le_antisymm
      (((lemma19 ha h.1 hn hb.1 hb.2) i).trans hz.le) (hb.1.1 _)⟩
  | priced hx p hp v hv hm hi =>
    refine ⟨le_rfl,?_⟩
    intro b hb
    have hu := (h.sign ha ht).resolve_left fun hg =>
      hn.not_gt (gain_lt.mpr fun j => sub_pos.mpr (hg j))
    exact lemma21 hp (h.1.box ha) hv hi ⟨hb.1.1,lemma19 ha h.1 hn hb.1 hb.2⟩
      (fun j hj => (hu j).trans_lt (hb.2 j hj))

inductive Trace (E : Economy ι) (a : Vec ι) : Finset ι → Bool → ℕ → ℕ → Prop where
  | empty {S : Finset ι} (he : ¬ S.Nonempty) : Trace E a S true 0 0
  | found {S : Finset ι} [Nonempty S] (x : Vec S)
      (ho : (E.project S).Greatest (restrict S a) (restrict S (E.u a)) x)
      (hg : ∀ i, restrict S (E.u a) i < (E.project S).u x i) :
      Trace E a S false 1 2
  | drop {S : Finset ι} [Nonempty S] (x : Vec S)
      (ho : (E.project S).Greatest (restrict S a) (restrict S (E.u a)) x)
      (hn : (E.project S).gain (restrict S (E.u a)) x ≤ 0)
      (i : S) {q : ℕ} (hc : (E.project S).Cut x i q) {v : Bool} {r c : ℕ}
      (next : Trace E a (S.erase i.val) v r c) :
      Trace E a S v (r+1) (c+q)

theorem trace_exists (O : Oracle) (E : Economy ι) (ha : a ∈ Box) (S : Finset ι) :
    ∃ v r c, E.Trace a S v r c := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · have := hs.to_subtype
      let x := select O (E.project S) _ (restrict S (E.u a)) (restrict_box S ha)
      by_cases h : 0 < (E.project S).gain (restrict S (E.u a)) x.val
      · exact ⟨_,_,_,.found x.val x.prop fun i => sub_pos.mp (gain_lt.mp h i)⟩
      obtain ⟨i,q,hc⟩ := cut_exists O (restrict_box S ha) x.prop
      obtain ⟨v,r,c,tr⟩ := ih _ (Finset.erase_ssubset i.prop)
      exact ⟨_,_,_,.drop x.val x.prop (le_of_not_gt h) i hc tr⟩
    exact ⟨_,_,_,.empty hs⟩

theorem Trace.sound {S : Finset ι} {v : Bool} {r c : ℕ} (tr : E.Trace a S v r c)
    (ha : a ∈ Box) (hz : E.u 0 ≤ E.u a) (hs : E.Survive a S) :
    (v = true ↔ E.Core a) ∧ r ≤ S.card ∧ (v = true → r = S.card) ∧ c ≤ 4*r := by
  induction tr with
  | @empty S he =>
    have h0 := Finset.not_nonempty_iff_eq_empty.mp he
    exact ⟨iff_of_true rfl (none_left hz he hs),Nat.zero_le _,fun _ => by simp [h0],le_rfl⟩
  | @found S inst x ho hg =>
    obtain ⟨i⟩ := inst
    have hn : S.Nonempty := ⟨i.val,i.prop⟩
    have hl := pad_le S ha.1 ho.1.1
    have hd : E.Blocks a (S : Set ι) (pad S x) :=
      ⟨hn,⟨hl.1,hl.2.trans ha.2⟩,pad_sup S x,fun j hj => hg ⟨j,hj⟩⟩
    exact ⟨iff_of_false (by decide) (fun h => h _ _ hd),Finset.card_pos.mpr hn,
      by simp,by decide⟩
  | @drop S inst x ho hn i q hc v r c next ih =>
    obtain ⟨hq,hsafe⟩ := hc.safe (restrict_box S ha) (E.project_bound S ha) ho hn
    obtain ⟨hv,hr,he,hc'⟩ := ih (after_delete hs i hsafe)
    have hmem := Finset.card_erase_of_mem i.prop
    have hpos := Finset.card_pos.mpr (show S.Nonempty from ⟨i.val,i.prop⟩)
    exact ⟨hv,by omega,fun ht => by have := he ht; omega,by omega⟩

inductive Protocol [Nonempty ι] (E : Economy ι) (a : Vec ι) : Bool → ℕ → ℕ → Prop where
  | zero (hz : ¬ E.u 0 ≤ E.u a) : Protocol E a false 0 0
  | grand (hz : E.u 0 ≤ E.u a) (x : Vec ι) (ho : E.Opt 1 (E.u a) x)
      (hg : 0 < E.gain (E.u a) x) : Protocol E a false 0 1
  | start (hz : E.u 0 ≤ E.u a) (x : Vec ι) (ho : E.Opt 1 (E.u a) x)
      (hn : E.gain (E.u a) x ≤ 0) {v : Bool} {r c : ℕ}
      (tr : E.Trace a Finset.univ v r c) : Protocol E a v r (c+1)

theorem protocol_exists [Nonempty ι] (O : Oracle) (E : Economy ι) (ha : a ∈ Box) :
    ∃ v r c, E.Protocol a v r c := by
  by_cases hz : E.u 0 ≤ E.u a
  · let x := maximize O E 1 (E.u a) ⟨zero_le_one,le_rfl⟩
    rcases lt_or_ge 0 (E.gain (E.u a) x.val) with hp|hn
    · exact ⟨_,_,_,.grand hz x.val x.prop hp⟩
    obtain ⟨v,r,c,tr⟩ := trace_exists O E ha Finset.univ
    exact ⟨_,_,_,.start hz x.val x.prop hn tr⟩
  exact ⟨_,_,_,.zero hz⟩

theorem Protocol.sound [Nonempty ι] {v : Bool} {r c : ℕ}
    (run : E.Protocol a v r c) (ha : a ∈ Box) :
    (v = true ↔ E.Core a) ∧ r ≤ Fintype.card ι ∧ (v = true → r = Fintype.card ι) ∧
    c ≤ 4*r + 1 ∧ c ≤ 4*Fintype.card ι + 1 := by
  cases run with
  | zero hz =>
    obtain ⟨i,hi⟩ := not_forall.mp (show ¬ ∀ i, E.u 0 i ≤ E.u a i from hz)
    have hd : E.Blocks a {i} 0 := ⟨singleton_nonempty _,zero_box,fun _ _ => rfl,
      by simpa using lt_of_not_ge hi⟩
    exact ⟨iff_of_false (by decide) (fun h => h _ _ hd),Nat.zero_le _,by simp,
      Nat.zero_le _,Nat.zero_le _⟩
  | grand hz x ho hg =>
    have hd : E.Blocks a univ x := ⟨univ_nonempty,ho.1,by simp [Supported],
      fun i _ => sub_pos.mp (gain_lt.mp hg i)⟩
    exact ⟨iff_of_false (by decide) (fun h => h _ _ hd),Nat.zero_le _,by simp,le_rfl,by omega⟩
  | start hz x ho hn tr =>
    have hw : E.WeakPareto a := by
      intro y hy hi
      exact hn.not_gt ((gain_lt.mpr (fun i => sub_pos.mpr (hi i))).trans_le
        (show E.gain (E.u a) y ≤ E.gain (E.u a) x from ho.2 hy))
    obtain ⟨hv,hr,he,hc⟩ := tr.sound ha hz (survive_all ha hw)
    rw [Finset.card_univ] at hr he
    exact ⟨hv,hr,he,by omega,by omega⟩

end PublicGoods.Economy
