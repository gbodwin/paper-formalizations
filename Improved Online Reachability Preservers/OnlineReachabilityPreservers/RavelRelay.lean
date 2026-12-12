import OnlineReachabilityPreservers.RavelOutput
import OnlineReachabilityPreservers.RavelCompress

/-! A test on the original paths. Group the destinations of two successive
returns, the second early, provided the first has a later early alternative. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Ravel
open Finset
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p L : ℕ} {rows kept : Fin p → List (Fin n)} {i : Fin p} {x : Fin n}

def Target (rows : Fin p → List (Fin n)) (i : Fin p) (x t : Fin n) : Prop :=
  ∃ v y w, RowArcStart rows i x v ∧ (v = y ∨ Before rows i v y) ∧
    Return rows i x y ∧ Before rows i y w ∧ RowEarlyStart rows i x w ∧ RowEarlyStart rows i y t

noncomputable def relay (rows : Fin p → List (Fin n)) (L : ℕ) (i : Fin p) (x : Fin n) :=
  ((rows i).toFinset.filter (Target rows i x)).image fun t => (rows i).idxOf t / L

noncomputable def budget (rows : Fin p → List (Fin n)) (L : ℕ) :=
  ∑ a ∈ pieceIncidences rows univ, (relay rows L a.1 a.2).card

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

theorem witness (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (kept i).Sublist (rows i))
    (free : HalfBridgeFree (Before kept) 6)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ kept i → x ∈ kept j → y ∈ kept i → y ∈ kept j → x = y)
    (safe : ∀ P z B, ¬ SharedDeparture kept P z B)
    (hx : x ∈ rest kept L i) {k} (hit : k ∈ lower kept L i x) (nz : k.val ≠ 0) :
    ∃ t ∈ kept i, (kept i).idxOf t/L = k.val ∧ (rows i).idxOf t/L ∈ relay rows L i x := by
  have lift {j a b} (h : Before kept j a b) : Before rows j a b :=
    listBefore_of_sublist (ss j) (sub j) h
  have up {a b} (h : RowEarlyStart kept i a b) : RowEarlyStart rows i a b := by
    obtain ⟨ba,B,C,u,pb,pc,au,ub,lt⟩ := h
    exact ⟨lift ba,B,C,u,pb,pc,lift au,lift ub,lt⟩
  obtain ⟨on,miss⟩ := mem_sdiff.mp hx
  have apos : 0 < rowStartRank kept i (RowArcStart kept i x) :=
    Nat.pos_of_ne_zero fun e => miss (mem_filter.mpr ⟨on,.inl e⟩)
  obtain ⟨y,mem,rfl⟩ := mem_image.mp hit
  obtain ⟨_,⟨yx,A,C,z,ia,ic,xz,zy⟩,lo⟩ := mem_filter.mp mem
  rw [key_val ((sub i).nodup (ss i)) yx.1] at nz ⊢
  have yw : (kept i).idxOf y < early kept i x :=
    lt_of_not_ge fun le => lo.not_ge (Nat.div_le_div_right le)
  have epos : 0 < early kept i y :=
    (Nat.pos_of_ne_zero nz).trans_le (Nat.div_le_self _ L)
  obtain ⟨t,ht,te⟩ := score_attained epos
  obtain ⟨w,hw,we⟩ := score_attained (Nat.zero_le _ |>.trans_lt yw)
  obtain ⟨v,⟨vx,R,S,b,ir,is',arc⟩,ve⟩ := score_attained apos
  have five : HalfBridgeFree (Before kept) 5 := fun _ h => free (by omega)
  have le := rowArcStart_bound five (fun {_ _ _ _} ne => unique ne) safe yx.1 ia ic xz zy
  rw [ve] at le
  have vy : v = y ∨ Before rows i v y := by
    rcases le.eq_or_lt with eq | lt
    · exact .inl ((List.idxOf_inj vx.1).mp eq)
    exact .inr (lift ⟨vx.1,yx.1,lt⟩)
  refine ⟨t,ht.1.1,congrArg (· / L) te.symm, mem_image.mpr ⟨t,mem_filter.mpr
    ⟨List.mem_toFinset.mpr ((sub i).subset ht.1.1),v,y,w,⟨lift vx,R,S,b,ir,is',?_⟩,vy,
    ⟨lift yx,A,C,z,ia,ic,lift xz,lift zy⟩,lift ⟨yx.1,hw.1.1,yw.trans_eq we⟩,up hw,up ht⟩,rfl⟩⟩
  rcases arc with ⟨vb,xb,a⟩|⟨bv,bx,c⟩
  · exact .inl ⟨lift vb,lift xb,a⟩
  exact .inr ⟨lift bv,lift bx,c⟩

end OnlineReachabilityPreservers.Ravel
