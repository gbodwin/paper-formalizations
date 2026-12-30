import PackDebt
set_option autoImplicit false
namespace Bridge.Clean.Hop.Packing
open Dye Core
variable {P V X : Type} {s t : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p H k L B T h d M : Nat}

theorem extract (nd : s.Nodup) (inside : ∀ z ∈ s, z.2 ∈ vs)
    (E : Edge P V) (d h : Nat) (ph : 0<h) (j : Nat) (cap : s.length ≤ 2^j)
    (easy : ∀ t : Rows P V, t.Sublist s → ¬Tough E t d h) :
    ∃ t : Rows P V, t.Sublist s ∧ Ranked E t ∧ Bill h j s.length t.length d vs.length := by
  generalize size : s.length=n
  induction n using Nat.strongRecOn generalizing vs s j with
  | ind n ih =>
    by_cases ok : Ranked E s
    · exact ⟨s,List.Sublist.refl _,ok,by
        unfold Bill; rw [← size]
        exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) (Nat.le_add_right _ _)⟩
    by_cases low : ∃ z ∈ s, mass s Prod.snd z.2 < d
    · obtain ⟨z,m,b⟩ := low
      let u := select s (fun y => y.2 ≠ z.2)
      let l := select vs (fun x => x ≠ z.2)
      have le : u.Sublist s := sub
      have nt : u.length < n := by
        rw [← size]
        exact List.length_filter_lt_length_iff_exists.mpr ⟨z,m,by simp⟩
      have sub' : l.length < vs.length :=
        List.length_filter_lt_length_iff_exists.mpr ⟨z.2,inside _ m,by simp⟩
      have a : mass s Prod.snd z.2 + u.length = s.length := part s (fun y => y.2=z.2)
      obtain ⟨t,ts,rank,bill⟩ := ih _ nt (le.nodup nd) (vs:=l)
        (fun _ h => sel.mpr ⟨inside _ (sel.mp h).1,(sel.mp h).2⟩)
        (j:=j) (by omega) (fun _ h => easy _ (h.trans le)) rfl
      exact ⟨_,ts.trans le,rank,lowBill (by omega) (by omega) sub' bill⟩
    have dense : ∀ z ∈ s, d ≤ mass s Prod.snd z.2 := by
      intro z m; exact Nat.le_of_not_gt (fun b => low ⟨z,m,b⟩)
    have ex : ∃ u v S, Split E s u v S h := by
      apply Classical.byContradiction; intro no
      exact easy _ (List.Sublist.refl _) ⟨dense,ok,no⟩
    obtain ⟨u,v,S,b⟩ := ex
    have pos := b.less
    have sm := b.small
    have lt : u.length < n := by omega
    have big : 2 ≤ s.length := by
      have z := Nat.le_trans (Nat.le_mul_of_pos_left _ (show 0<2*h by omega)) b.cost
      omega
    cases j with
    | zero => simp at cap; omega
    | succ j =>
      let l := select vs S
      let w := select vs (fun x => ¬ S x)
      have la : l.length+w.length=vs.length := part vs S
      obtain ⟨a,au,ra,ba⟩ := ih _ lt (b.left.nodup nd) (vs:=l)
        (fun _ m => sel.mpr ⟨inside _ (b.left.subset m),b.cover _ m⟩)
        (j:=j) (by rw [Nat.pow_succ] at cap; omega)
        (fun _ m => easy _ (m.trans b.left)) rfl
      obtain ⟨c,cv,rc,bc⟩ := ih _ (show v.length<n by omega) (b.right.nodup nd) (vs:=w)
        (fun _ m => sel.mpr ⟨inside _ (b.right.subset m),b.off _ m⟩)
        (j:=j+1) (by omega) (fun _ m => easy _ (m.trans b.right)) rfl
      have cross : Across E a c ∨ Across E c a := b.across.imp
        (fun g _ _ _ p q => g (au.subset p) (cv.subset q))
        (fun g _ _ _ p q => g (cv.subset p) (au.subset q))
      obtain ⟨t,ts,rt,le⟩ := combine (S:=S) nd (au.trans b.left) (cv.trans b.right) ra rc
        (fun _ m => b.cover _ (au.subset m)) (fun _ m => b.off _ (cv.subset m)) cross
      exact ⟨_,ts,rt,size ▸ splitBill b.cost b.sum la le ba bc⟩

end Bridge.Clean.Hop.Packing
