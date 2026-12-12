import OnlineReachabilityPreservers.FullSevenReturnTriangle

/-! Erase all directed comparison triangles at constant cost. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
local notation "Before" => SourceAudit.BeforeIn
open Finset
variable {I V : Type*} [DecidableEq V] {rows : I → List V}

private theorem triangle_distinct
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j →
      y ∈ rows i → y ∈ rows j → x = y)
    {P Q T : I} {x y z : V}
    (yx : Before rows P y x) (xz : Before rows Q x z) (zy : Before rows T z y) : P ≠ Q := by
  rintro rfl
  by_cases h : P = T
  · subst T
    exact (yx.2.2.trans (xz.2.2.trans zy.2.2)).false
  exact listBefore_ne zy (unique h xz.2.1 zy.1 yx.1 zy.2.1)

/-- The selected rows may still contain long directed cycles. No three
retained comparisons, on any rows, form a directed triangle. -/
theorem exists_full_seven_triangle_cut [Fintype I] [Fintype V]
    (ss : ∀ i, (rows i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j →
      y ∈ rows i → y ∈ rows j → x = y)
    (free : BridgeFree (Before rows) 7) :
    ∃ kept : I → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      (∑ i, (rows i).length) ≤ 25 * ∑ i, (kept i).length ∧
      NoDirectedComparisonTriangle kept := by
  obtain ⟨land,B,C,spec⟩ := exists_seven_landing rows
  obtain ⟨kept,sub,mass,cut⟩ := seven_two_cuts rows ss B C
  have lift {i x y} (h : Before kept i x y) : Before rows i x y :=
    listBefore_of_sublist (ss i) (sub i) h
  have pick {P Q T : I} {x y z : V} (yx : Before kept P y x)
      (xz : Before kept Q x z) (zy : Before kept T z y) (R : I) (w : V) (alive : w ∈ kept R) :
      ∃ A D a u, R ≠ A ∧ R ≠ D ∧ T ≠ A ∧ T ≠ D ∧
        Before rows A y a ∧ Before rows D a u ∧ (u = z ∨ Before rows T u z) := by
    have p := lift yx
    have q := lift xz
    have t := lift zy
    have ret : SevenReturn rows T y z P Q :=
      ⟨t.1,triangle_distinct (@unique) t p q,(triangle_distinct (@unique) q t p).symm,x,p,q⟩
    obtain ⟨hit,which,_,least⟩ := spec T y t.2.1
    have le := least z P Q ret
    rcases which with eq | back
    · rw [eq] at le
      exact (t.2.2.not_ge le).elim
    have safe := cut T y R w zy.2.1 alive
    obtain ⟨_,tb,tc,a,ya,au⟩ := back
    refine ⟨B T y,C T y,a,land T y,(safe.1 tb).symm,(safe.2 tc).symm,tb,tc,ya,au,?_⟩
    rcases le.eq_or_lt with eq|lt
    · exact .inl ((List.idxOf_inj hit).mp eq)
    exact .inr ⟨hit,t.1,lt⟩
  refine ⟨kept,sub,mass,?_⟩
  intro P Q T y x z yx xz zy
  obtain ⟨A,D,a,u,pa,pd,ta,_,ya,au,uz⟩ := pick yx xz zy P y yx.1
  obtain ⟨E,F,b,v,safeE,pf,_,qf,zb,bv,vx⟩ := pick zy yx xz P y yx.1
  have p := lift yx
  have q := lift xz
  have t := lift zy
  have pq := triangle_distinct (@unique) p q t
  have pt := (triangle_distinct (@unique) t p q).symm
  have qt := triangle_distinct (@unique) q t p
  exact fullSeven_forbid_two_landings (@unique) free pq pt qt pa pd safeE pf ta qf
    p q t ya au uz zb bv vx

end OnlineReachabilityPreservers
