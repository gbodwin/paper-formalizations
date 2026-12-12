import OnlineReachabilityPreservers.RavelOutput

/-! Keep the first landing as well as the destination in the input witness. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Ravel
open Finset
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p L : ℕ} {rows kept : Fin p → List (Fin n)} {i : Fin p} {x : Fin n}

def Via (rows : Fin p → List (Fin n)) (i : Fin p) (x y t : Fin n) : Prop :=
  ∃ v w, RowArcStart rows i x v ∧ (v = y ∨ Before rows i v y) ∧
    Return rows i x y ∧ Before rows i y w ∧ RowEarlyStart rows i x w ∧ RowEarlyStart rows i y t

theorem Via.lift {y t} (link : Via kept i x y t)
    (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (kept i).Sublist (rows i)) : Via rows i x y t := by
  have step {j a b} (h : Before kept j a b) : Before rows j a b :=
    listBefore_of_sublist (ss j) (sub j) h
  have up {a b} (h : RowEarlyStart kept i a b) : RowEarlyStart rows i a b := by
    obtain ⟨ba,B,C,u,pb,pc,au,ub,lt⟩ := h
    exact ⟨step ba,B,C,u,pb,pc,step au,step ub,lt⟩
  obtain ⟨v,w,⟨vx,R,S,b,ir,is',arc⟩,vy,⟨yx,A,B,z,ia,ib,xz,zy⟩,yw,xw,yt⟩ := link
  refine ⟨v,w,⟨step vx,R,S,b,ir,is',?_⟩,vy.imp_right step,
    ⟨step yx,A,B,z,ia,ib,step xz,step zy⟩,step yw,up xw,up yt⟩
  rcases arc with ⟨vb,xb,a⟩|⟨bv,bx,c⟩
  · exact .inl ⟨step vb,step xb,a⟩
  exact .inr ⟨step bv,step bx,c⟩

private theorem score_attained {i : Fin p} {f : Fin n → Prop}
    (pos : 0 < rowStartRank rows i f) :
    ∃ y, f y ∧ rowStartRank rows i f = (rows i).idxOf y := by
  classical
  let s := (rows i).toFinset.filter f
  have ne : s.Nonempty := by
    by_contra! empty
    change 0 < s.sup (rows i).idxOf at pos
    simp [empty] at pos
  obtain ⟨y,on,eq⟩ := exists_mem_eq_sup s ne (rows i).idxOf
  exact ⟨y,(mem_filter.mp on).2,eq⟩

theorem via_of_key (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (kept i).Sublist (rows i))
    (free : HalfBridgeFree (Before kept) 6)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ kept i → x ∈ kept j → y ∈ kept i → y ∈ kept j → x = y)
    (safe : ∀ P z B, ¬ SharedDeparture kept P z B)
    (hx : x ∈ rest kept L i) {k} (hit : k ∈ lower kept L i x) (nz : k.val ≠ 0) :
    ∃ y t, key kept L i y = k ∧ t ∈ kept i ∧ (kept i).idxOf t/L = k.val ∧ Via rows i x y t := by
  obtain ⟨on,miss⟩ := mem_sdiff.mp hx
  have apos : 0 < rowStartRank kept i (RowArcStart kept i x) :=
    Nat.pos_of_ne_zero fun e => miss (mem_filter.mpr ⟨on,.inl e⟩)
  obtain ⟨y,mem,rfl⟩ := mem_image.mp hit
  obtain ⟨_,⟨yx,A,C,z,ia,ic,xz,zy⟩,lo⟩ := mem_filter.mp mem
  have kval := key_val (L := L) ((sub i).nodup (ss i)) yx.1
  rw [kval] at nz
  have yw : (kept i).idxOf y < early kept i x :=
    lt_of_not_ge fun le => lo.not_ge (Nat.div_le_div_right le)
  have epos : 0 < early kept i y :=
    (Nat.pos_of_ne_zero nz).trans_le (Nat.div_le_self _ L)
  obtain ⟨t,ht,te⟩ := score_attained epos
  obtain ⟨w,hw,we⟩ := score_attained (Nat.zero_le _ |>.trans_lt yw)
  obtain ⟨v,arc,ve⟩ := score_attained apos
  have five : HalfBridgeFree (Before kept) 5 := fun _ h => free (by omega)
  have le := rowArcStart_bound five (fun {_ _ _ _} ne => unique ne) safe yx.1 ia ic xz zy
  rw [ve] at le
  have vy : v = y ∨ Before kept i v y := by
    rcases le.eq_or_lt with eq | lt
    · exact .inl ((List.idxOf_inj arc.1.1).mp eq)
    exact .inr ⟨arc.1.1,yx.1,lt⟩
  refine ⟨y,t,rfl,ht.1.1,(congrArg (· / L) te.symm).trans kval.symm,Via.lift ?_ ss sub⟩
  exact ⟨v,w,arc,vy,⟨yx,A,C,z,ia,ic,xz,zy⟩,⟨yx.1,hw.1.1,yw.trans_eq we⟩,hw,ht⟩

end OnlineReachabilityPreservers.Ravel
