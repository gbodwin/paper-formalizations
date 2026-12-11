import OnlineReachabilityPreservers.HalfFivePartnerForestRepair

set_option autoImplicit false

namespace OnlineReachabilityPreservers

local notation "Before" => SourceAudit.BeforeIn

variable {V : Type*} [LinearOrder V] {p : ℕ} {rows : Fin p → List V}
  {A B C D : Fin p} {x : V}

/-- The common label has both a predecessor and a successor in the
intersection, as read along the first row. -/
def InteriorReverse (rows : Fin p → List V) (x : V) (i j : Fin p) : Prop :=
  (∃ y, Before rows i y x ∧ Before rows j x y) ∧
  (∃ z, Before rows i x z ∧ Before rows j z x)

theorem InteriorReverse.symm (h : InteriorReverse rows x A B) : InteriorReverse rows x B A := by
  obtain ⟨⟨y,ay,by'⟩,⟨z,az,bz⟩⟩ := h
  exact ⟨⟨z,bz,az⟩,⟨y,by',ay⟩⟩

private theorem detour (free : HalfBridgeFree (Before rows) 4)
    {u v w z : V} (ab : A ≠ B) (ac : A ≠ C) (ad : A ≠ D) (bc : B ≠ C)
    (bd : B ≠ D) (cd : C ≠ D)
    (uv : Before rows A u v) (vw : Before rows B v w)
    (wz : Before rows C w z) (uz : Before rows D u z) : D < C := by
  have uw : u ≠ w := by
    rintro rfl
    exact no_parallel_list_steps free (by decide) cd wz uz
  have vz : v ≠ z := by
    rintro rfl
    exact no_parallel_list_steps free (by decide) ad uv uz
  have h1 := listBefore_ne uv
  have h2 := listBefore_ne vw
  have h3 := listBefore_ne wz
  have h4 := listBefore_ne uz
  let b : Bridge (Before rows) 2 :=
    { vertex := ![u,v,w,z]
      arc := ![A,B,C]
      river := D
      distinctVertices := by
        intro i j eq
        fin_cases i <;> fin_cases j <;> simp at eq ⊢ <;> grind
      distinctArcs := by
        intro i j eq
        fin_cases i <;> fin_cases j <;> simp at eq ⊢ <;> grind
      river_ne_arc := by intro i; fin_cases i; exacts [ad.symm,bd.symm,cd.symm]
      riverStep := uz
      arcStep := by intro i; fin_cases i; exacts [uv,vw,wz] }
  exact lt_of_le_of_ne (le_of_not_gt (fun h => free le_rfl b h)) cd.symm

private theorem ordered_interior_obstruction (free : HalfBridgeFree (Before rows) 4)
    (ab : A < B) (bc : B < C) (ad : A ≠ D) (bd : B ≠ D) (cd : C ≠ D)
    (left : InteriorReverse rows x B A) (mid : InteriorReverse rows x B C)
    (right : InteriorReverse rows x C D) : False := by
  obtain ⟨⟨a,ba,aa⟩,⟨e,be,ae⟩⟩ := left
  obtain ⟨⟨b,bb,cb⟩,⟨f,bf,cf⟩⟩ := mid
  obtain ⟨d,cc,dd⟩ := right.2
  have ac := ab.trans bc
  have step : Before rows B b a := by
    have ne : b ≠ a := by
      rintro rfl
      exact no_parallel_list_steps free (by decide) ac.ne aa cb
    exact (listBefore_total bb.1 ba.1 ne).resolve_right fun h =>
      free (by decide) (threeListBridge ab.ne ac.ne' bc.ne' aa h cb) bc
  have other : Before rows B e f := by
    have ne : e ≠ f := by
      rintro rfl
      exact no_parallel_list_steps free (by decide) ac.ne ae cf
    exact (listBefore_total be.2.1 bf.2.1 ne).resolve_right fun h =>
      free (by decide) (threeListBridge ab.ne' bc.ne' ac.ne' h ae cf) ac
  have cross : Before rows C d b := by
    have ne : d ≠ b := by
      rintro rfl
      exact no_parallel_list_steps free (by decide) bd bb dd
    exact (listBefore_total cc.2.1 cb.2.1 ne).resolve_right fun h =>
      ab.not_gt (detour free cd ac.ne' bc.ne' ad.symm bd.symm ab.ne h dd aa step)
  have be' : Before rows B b e := ⟨bb.1,be.2.1,bb.2.2.trans be.2.2⟩
  have fd : Before rows C f d := ⟨cf.1,cc.2.1,cf.2.2.trans cc.2.2⟩
  exact lt_asymm (detour free bc.ne bd ab.ne' cd ac.ne' ad.symm other fd dd ae)
    (detour free bc.ne' ac.ne' cd ab.ne' bd ad cross be' ae dd)

theorem InteriorReverse.ne (h : InteriorReverse rows x A B) : A ≠ B := by
  rintro rfl
  obtain ⟨_,a,b⟩ := h.1
  exact lt_asymm a.2.2 b.2.2

private theorem no_interior_forward (free : HalfBridgeFree (Before rows) 4)
    (bc : B < C) (ac : A ≠ C) (bd : B ≠ D)
    (left : InteriorReverse rows x B A) (mid : InteriorReverse rows x B C)
    (right : InteriorReverse rows x C D) : False := by
  have ab : A < B := (lt_or_gt_of_ne left.ne.symm).resolve_right fun ba =>
    ac (laterReversePartner_unique free (by decide) ⟨ba,left.1⟩ ⟨bc,mid.1⟩)
  have ad : A ≠ D := by
    rintro rfl
    exact bc.ne (laterReversePartner_unique free (by decide) ⟨ab,left.symm.1⟩
      ⟨ab.trans bc,right.symm.1⟩)
  exact ordered_interior_obstruction free ab bc ad bd right.ne left mid right

/-- In the graph of reversals interior at a fixed label, each edge
has a leaf endpoint. The outer rows may even coincide. -/
theorem no_three_interior_reversals (free : HalfBridgeFree (Before rows) 4)
    (ac : A ≠ C) (bd : B ≠ D)
    (left : InteriorReverse rows x B A) (mid : InteriorReverse rows x B C)
    (right : InteriorReverse rows x C D) : False := by
  rcases lt_or_gt_of_ne mid.ne with bc | cb
  · exact no_interior_forward free bc ac bd left mid right
  · exact no_interior_forward free cb bd.symm ac.symm right mid.symm left

end OnlineReachabilityPreservers
