import OnlineReachabilityPreservers.ShoreDiagonal

/-! A conflict after reservation and coloring has a diagonal in the
original marking. This uses one lower bound from the triangle and one
upper bound from the return, on opposite sides of the gap. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Shore
open Finset Detour OrderedExpansion NarrowBudget HalfCrossing AllCrossings LastArc Comparison
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {src rows out : Family n p} {f : Score n p}

theorem barrier_of_independent (ss : ∀ i, (src i).Nodup) (base : Support src out 6)
    (one : Unique src) (part : ∀ i, (rows i).Sublist (src i))
    (sub : ∀ i, (out i).Sublist (rows i)) (score : Between src W f)
    (go : ∀ i, ∀ x ∈ out i, Moves src W i x)
    (back : ∀ i, ∀ x ∈ out i, Backups src out W i x (left src W i x) (right src W i x))
    (same : ∀ i, ∀ x ∈ out i, ∀ y ∈ out i, shade src W f i x = shade src W f i y)
    (indep : ∀ i, ∀ x ∈ out i, ∀ y ∈ out i, ¬ Diagonal src rows W f i x y) :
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
    have up {r} (h : r ∈ out i) : (left src W i r).val ≤ f i r ∧
        f i r ≤ (right src W i r).val := by
      have test := (hom h t.first.1).trans sign
      have ord : (left src W i r).val ≤ (right src W i r).val := of_decide_eq_true test
      simpa only [min_eq_left ord,max_eq_right ord] using score i r
    have low : block src W i x + 2^(f i x) ≤ block src W i v := by
      rw [last]
      exact (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide : 0 < 2)
        (up t.first.1).2) _).trans hi
    have high : block src W i v < block src W i x + 2^(f i v+1) := by
      by_contra! bad
      apply (fits ss (go i v yv.2.1)).leftCap w
      apply basic
      rw [first]
      exact (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide : 0 < 2)
        (Nat.succ_le_succ (up yv.2.1).1)) _).trans bad
    have eq := same i x t.first.1 v yv.2.1
    exact indep i x t.first.1 v yv.2.1 ⟨eq,strict_of_tint low high (fun _ => congrArg Prod.snd eq),
      .inl ⟨sign,⟨w,y,corners⟩,low,high⟩⟩
  | false =>
    have down {r} (h : r ∈ out i) : (right src W i r).val ≤ f i r ∧
        f i r ≤ (left src W i r).val := by
      have test := (hom h t.first.1).trans sign
      have ord : (right src W i r).val ≤ (left src W i r).val :=
        (lt_of_not_ge (of_decide_eq_false test) : right src W i r < left src W i r).le
      simpa only [min_eq_right ord,max_eq_left ord] using score i r
    have low : block src W i w + 2^(f i y) ≤ block src W i y := by
      rw [first]
      exact (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide : 0 < 2)
        (down yv.1).2) _).trans lo
    have high : block src W i y < block src W i w + 2^(f i w+1) := by
      by_contra! bad
      apply (fits ss (go i w wx.1)).rightCap v
      apply basic
      rw [last]
      exact (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide : 0 < 2)
        (Nat.succ_le_succ (down wx.1).1)) _).trans bad
    have eq := same i y yv.1 w wx.1
    refine indep i y yv.1 w wx.1 ⟨eq,strict_of_tint low high ?_,
      .inr ⟨(hom yv.1 t.first.1).trans sign,⟨x,v,corners⟩,low,high⟩⟩
    intro tie
    have sameTint : tint (block src W i w) (2^(f i w)) =
        tint (block src W i y) (2^(f i y)) := (congrArg Prod.snd eq).symm
    rw [tie] at sameTint ⊢
    exact sameTint

end OnlineReachabilityPreservers.Shore
