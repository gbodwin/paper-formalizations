import OnlineReachabilityPreservers.ShoreIntervals

/-! A diagonal must pass the distance test even using the least
favorable endpoints of both score intervals. All six vertices of
its witness are retained in the marking. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Shore
open Finset Detour OrderedExpansion NarrowBudget HalfCrossing AllCrossings LastArc Comparison
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {src rows out : Family n p} {i : Fin p} {x y : Fin n}

def Tight (src rows : Family n p) (W : ℕ) (i : Fin p) (r s : Fin n) :=
  shade src W (lowEnd src W) i r = shade src W (lowEnd src W) i s ∧
    ((side src W i r = true ∧ (∃ w y, Corners src rows W i w r y s) ∧
        block src W i r + 2^(highEnd src W i r) ≤ block src W i s ∧
        block src W i s < block src W i r + 2^(lowEnd src W i s+1)) ∨
     (side src W i r = false ∧ (∃ x v, Corners src rows W i s x r v) ∧
        block src W i s + 2^(highEnd src W i r) ≤ block src W i r ∧
        block src W i r < block src W i s + 2^(lowEnd src W i s+1)))

theorem Tight.bounds (e : Tight src rows W i x y) :
    highEnd src W i x ≤ lowEnd src W i y ∧ lowEnd src W i x < lowEnd src W i y := by
  have tintEq : tint (block src W i x) (2^(lowEnd src W i x)) =
      tint (block src W i y) (2^(lowEnd src W i y)) := congrArg Prod.snd e.1
  have le : lowEnd src W i x ≤ highEnd src W i x := min_le_max
  have order {a b : ℕ} (lo : a + 2^(highEnd src W i x) ≤ b)
      (hi : b < a + 2^(lowEnd src W i y+1)) :
      highEnd src W i x ≤ lowEnd src W i y := by
    by_contra! bad
    have := Nat.pow_le_pow_right (by decide : 0 < 2) bad
    omega
  have weak := Nat.pow_le_pow_right (by decide : 0 < 2) le
  rcases e.2 with ⟨_,_,a,b⟩ | ⟨_,_,a,b⟩
  · exact ⟨order a b,strict_of_tint ((Nat.add_le_add_left weak _).trans a) b (fun _ => tintEq)⟩
  refine ⟨order a b,strict_of_tint ((Nat.add_le_add_left weak _).trans a) b ?_⟩
  intro eq
  rw [eq] at tintEq ⊢
  exact tintEq.symm

theorem Tight.lift (e : Tight src out W i x y)
    (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (out i).Sublist (rows i)) :
    Tight src rows W i x y := by
  refine ⟨e.1,?_⟩
  rcases e.2 with ⟨s,⟨w,z,h⟩,bound⟩ | ⟨s,⟨z,v,h⟩,bound⟩
  · exact .inl ⟨s,⟨w,z,h.lift ss sub⟩,bound⟩
  exact .inr ⟨s,⟨z,v,h.lift ss sub⟩,bound⟩

theorem barrier_of_tight (ss : ∀ i, (src i).Nodup) (base : Support src out 6)
    (one : Unique src) (part : ∀ i, (rows i).Sublist (src i))
    (sub : ∀ i, (out i).Sublist (rows i))
    (go : ∀ i, ∀ x ∈ out i, Moves src W i x)
    (back : ∀ i, ∀ x ∈ out i, Backups src out W i x (left src W i x) (right src W i x))
    (same : ∀ i, ∀ x ∈ out i, ∀ y ∈ out i, shade src W (lowEnd src W) i x = shade src W (lowEnd src W) i y)
    (indep : ∀ i, ∀ x ∈ out i, ∀ y ∈ out i, ¬ Tight src rows W i x y) :
    Barrier src out W := by
  constructor
  · intro i j a x y z t
    have low := (distances base one t (back _ _ t.first.1) (back _ _ t.first.2.1)).1
    exact lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.two_pow_pos _)) low
  intro i j a x y z b c u v w t jump six yz xz vu uw yv wx first last
  have corners : Corners src rows W i w x y v :=
    Corners.lift (show Corners src out W i w x y v from
      ⟨j,a,b,c,z,u,t,jump,six,yz,xz,vu,uw,yv,wx,first,last⟩)
        (fun h => (part h).nodup (ss h)) sub
  have ret : Jump src i v w b c u :=
    ⟨jump.1,jump.2.1,jump.2.2.1,base.lift vu.1,base.lift uw.1⟩
  obtain ⟨lo,hi⟩ := distances base one t (back _ _ t.first.1) (back _ _ t.first.2.1)
  have hom {r s} (hr : r ∈ out i) (hs : s ∈ out i) :
      side src W i r = side src W i s := congrArg Prod.fst (same i r hr s hs)
  have basic {d} (h : block src W i w + d ≤ block src W i v) :
      Reach src W i v w d :=
    ⟨(base.lift yv).2.1,(base.lift wx).1,h,b,c,u,ret⟩
  cases sign : side src W i x with
  | true =>
    have up {r} (h : r ∈ out i) : (left src W i r).val ≤ (right src W i r).val :=
      of_decide_eq_true ((hom h t.first.1).trans sign)
    refine indep i x t.first.1 v yv.2.1 ⟨same _ _ t.first.1 _ yv.2.1,
      .inl ⟨sign,⟨w,y,corners⟩,?_,?_⟩⟩
    · rw [highEnd,max_eq_right (up t.first.1),last]
      exact hi
    rw [lowEnd,min_eq_left (up yv.2.1)]
    by_contra! bad
    apply (fits ss (go i v yv.2.1)).leftCap w
    apply basic
    rwa [first]
  | false =>
    have down {r} (h : r ∈ out i) : (right src W i r).val ≤ (left src W i r).val :=
      (lt_of_not_ge (of_decide_eq_false ((hom h t.first.1).trans sign)) :
        right src W i r < left src W i r).le
    refine indep i y yv.1 w wx.1 ⟨same _ _ yv.1 _ wx.1,
      .inr ⟨(hom yv.1 t.first.1).trans sign,⟨x,v,corners⟩,?_,?_⟩⟩
    · rw [highEnd,max_eq_left (down yv.1),first]
      exact lo
    rw [lowEnd,min_eq_right (down wx.1)]
    by_contra! bad
    apply (fits ss (go i w wx.1)).rightCap v
    apply basic
    rwa [last]

end OnlineReachabilityPreservers.Shore
