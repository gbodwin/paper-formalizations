import VFTEmulators.Policy
namespace VFTEmulators.Policy.Input
open Finset
open scoped Classical ENNReal
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {d : ℕ}
  (X : Input V) (f : ℕ) (c : Coins V d) {a e : Sym2 V} {p : V × V}

theorem selected (he : e ∈ X.S f c) : X.Can f c e (X.fault f c e) := by
  have h := (X.viewAt f c (X.input f c he)).2.mp he
  rw [fault,dite_eq_left h]
  exact h.choose_spec

theorem chosen (he : e ∈ X.S f c) :
    forces (light X.toInput e) (X.pre f c e).2 unitW f 5 (orientation e).1 (orientation e).2
      (X.fault f c e) :=
  X.accept f _ _ _ (X.input f c he) (X.selected f c he)

theorem testAt (he : e ∈ X.G) (x y : V) :
    (e,x,y) ∈ X.trials f c ↔ (∃ F, X.Can f c e F) ∧
      Adj (X.pre f c e).1.toFinset (orientation e).1 x ∧ x ∉ X.fault f c e ∧
      Adj (X.pre f c e).1.toFinset (orientation e).2 y ∧ y ∉ X.fault f c e ∧ x ≠ y := by
  obtain ⟨a,b⟩ := X.viewAt f c he
  simp only [trials,mem_filter,mem_univ,true_and,middle_iff (show orientation e =
    ((orientation e).1,(orientation e).2) from rfl),Adj,a,b,and_assoc]

theorem predictable : Bet.Predict (fun i => X.rank i.1) (X.trials f (d := d)) := by
  rintro c ⟨e,x,y⟩ ⟨b,u,v⟩ z le
  change X.rank e ≤ X.rank b at le
  let c' := Function.update c (b,u,v) z
  by_cases he : e ∈ X.G
  · obtain ⟨_,_,_,_,lt,_⟩ := X.splitAt he
    have same : X.pre f c' e = X.pre f c e := by
      have changeStep (j : Sym2 V) (hj : j ∈ X.past e) (s : State V) :
          X.next f c' s j = X.next f c s j := by
        have ne : j ≠ b := fun eq => (not_lt_of_ge le) ((lt b).mpr (eq ▸ hj))
        have coins : toss c' j = toss c j := by
          funext x y
          exact Function.update_of_ne (by simp [ne] : (j,x,y) ≠ (b,u,v)) _ _
        unfold next step pairs
        dsimp only
        rw [orient_eq,coins]
      suffices aux : ∀ l : List (Sym2 V), (∀ a ∈ l, a ∈ X.past e) → ∀ s : State V, l.foldl (X.next f c') s = l.foldl (X.next f c) s from aux _ (fun _ h => h) _
      intro l
      induction l with
      | nil => simp
      | cons i l ih =>
        intro sub s
        rw [List.foldl_cons,List.foldl_cons,changeStep i (sub i (by simp)),ih (fun a ha => sub a (by simp [ha]))]
    rw [X.testAt f _ he,X.testAt f _ he]
    change (∃ F, X.Can f c' e F) ∧ _ ↔ _
    have eF : X.Can f c' e = X.Can f c e := by unfold Can; rw [same]
    have fF : X.fault f c' e = X.fault f c e := by unfold fault; rw [eF]
    simp only [show Function.update c (b,u,v) z = c' from rfl,same,eF,fF]
  have no (w : Coins V d) : (e,x,y) ∉ X.trials f w := fun h =>
    he (X.input f w (mem_filter.mp h).2.1)
  exact iff_of_false (no _) (no _)

theorem strict (h : (e,p) ∈ X.trials f c) : s(p.1,p.2) ∉ (X.pre f c e).2 := by
  obtain ⟨x,y⟩ := p
  have ins := (mem_filter.mp h).2.1
  have ce := X.chosen f c ins
  have he := X.input f c ins
  obtain ⟨_,ax,hx,by',hy,_⟩ := (X.testAt f c he x y).mp h
  let u := (orientation e).1
  let v := (orientation e).2
  have eg : Adj (light X.toInput e) u v := by
    rw [← orient_eq e] at he
    exact ⟨X.simple _ _ he,mem_filter.mpr ⟨he,by rw [orient_eq]⟩⟩
  obtain ⟨_,_,_,_,_,small⟩ := X.splitAt he
  have unit {i j} (hi : i ∉ X.fault f c e) (hj : j ∉ X.fault f c e)
      (a : Adj (X.pre f c e).1.toFinset i j) :
      cost (light X.toInput e) (X.pre f c e).2 unitW (X.fault f c e) i j ≤
        ((1 : ℕ) : ℝ≥0∞)*1 := by
    have g := X.input f c (((X.viewAt f c he).1 _).mp a.2).1
    have l := small _ (List.mem_toFinset.mp ((X.sub f c (X.past e)).1 a.2))
    rw [Nat.cast_one,one_mul]
    exact (edge _ hi hj (a.mono (X.sub f c (X.past e)).2)).trans
      (edge unitW hi hj ⟨a.1,mem_filter.mpr ⟨g,l⟩⟩)
  have mem := one_shortcut (W := fun _ => 1) (t:=5) (c:=1) hx hy
    (edge unitW ce.2.1 ce.2.2.1 eg) ce.2.2.2
    (unit hx ce.2.1 ax.rev) (unit ce.2.2.1 hy by') rfl (by decide)
  intro old
  have t := (useful_iff.mp mem).2
  rw [insert_eq_of_mem old] at t
  exact ce.2.2.2.not_ge t

theorem pushed (he : e ∈ X.S f c) :
    X.next f c (X.pre f c e) e =
    ((X.pre f c e).1 ++ [e],insert e (X.pre f c e).2 ∪
      pairs d (toss c) ((X.pre f c e).1 ++ [e]) (orientation e).1 (orientation e).2
        (X.fault f c e)) := by
  have H := (X.viewAt f c (X.input f c he)).2.mp he
  unfold fault next step
  rw [dite_eq_left H]
  dsimp only
  unfold Can at H
  rw [dite_eq_left H]
  rfl

theorem blocked (h : (e,p) ∈ X.trials f c) (old : (a,p) ∈ X.trials f c)
    (lt : X.rank a < X.rank e) : (c (a,p)).val ≠ 0 := by
  intro hit
  apply X.strict f c h
  have ia := (mem_filter.mp old).2.1
  obtain ⟨_,_,_,_,before,_⟩ := X.splitAt (X.input f c (mem_filter.mp h).2.1)
  obtain ⟨l,r,eq⟩ := List.mem_iff_append.mp ((before a).mp lt)
  have cut : X.past a = l := by
    obtain ⟨t,H,_⟩ := X.splitAt (X.input f c (mem_filter.mp h).2.1)
    rw [eq,List.append_assoc,List.cons_append] at H
    have nd : X.order.Nodup := (ordered X.G X.W).2.1
    rw [H] at nd
    have ne : a ∉ l := fun m => (List.nodup_append.mp nd).2.2 a m _ (by simp) rfl
    simp [past,rank,H,List.idxOf_append_of_notMem ne]
  subst l
  have E : X.pre f c e = r.foldl (X.next f c) (X.next f c (X.pre f c a) a) := by
    simp [pre,state,eq,List.foldl_append]
  rw [E]
  apply X.run_inc
  rw [X.pushed f c ia]
  obtain ⟨x,y⟩ := p
  obtain ⟨_,hx,fx,hy,fy,ne⟩ := (X.testAt f c (X.input f c ia) x y).mp old
  apply mem_union_right
  apply mem_image.mpr
  refine ⟨(x,y),?_,rfl⟩
  simp only [mem_filter,mem_univ,true_and]
  refine ⟨ne,fx,fy,hx.mono ?_,hy.mono ?_,?_⟩
  · simp
  · simp
  · rw [orient_eq]; exact hit

end
end VFTEmulators.Policy.Input
