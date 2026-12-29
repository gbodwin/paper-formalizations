import PartialEFT.LeftPanel
import PartialEFT.ExactOrder
namespace PartialEFT.Suzuki.Return
open Wilson MulAction Incidence
open scoped Pointwise
variable {K : Type} [Field K] [CharP K 2] [Finite K] (T : Twist K)

noncomputable def actionData : Wilson.Data K (ambient T) where
  s := reflect T
  sq := square T
  mirror_support := mirror_sparse T
  fixed := fixed T
  generate := generators T
  factor b := by
    cases b
    · exact left_factor T
    · exact right_factor T

theorem point_exists (x : Option K) :
    (axes K 2,pointSet x) ∈ orbit (ambient T) (axes K 2,axes K 1) := by
  cases x with
  | none => rw [point_none]; exact mem_orbit_self _
  | some t =>
    obtain ⟨u,p,h⟩ := produce T t
    have q : Tracks K u 0 0 := positiveTrack (i := 0) (by decide) p
    have a : u • axes K 2 = axes K 2 := root_fixed q
    have b : reflect T false • axes K 2 = axes K 2 := fixed T false
    exact mem_orbit_iff.mpr ⟨u*reflect T false,Prod.ext
      ((mul_smul _ _ _).trans (by rw [b,a])) ((mul_smul _ _ _).trans h.symm)⟩

noncomputable def points (x : Option K) : orbit (ambient T) (axes K 1) :=
  (graph T).line ⟨(axes K 2,pointSet x),point_exists T x⟩

noncomputable def rootLine : orbit (ambient T) (axes K 2) := ⟨_,mem_orbit_self _⟩

theorem left_regular [Fintype (orbit (ambient T) (axes K 2,axes K 1))]
    [DecidableEq (orbit (ambient T) (axes K 2))] :
    Regular (graph T).point (Nat.card K+1) := by
  let _ := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card,← Fintype.card_option]
  intro z
  obtain ⟨g,h⟩ := exists_smul_eq (ambient T) (rootLine T) z
  let m := Suzuki.act (ambient T) (axes K 2) (axes K 1) g
  have e : m.left (rootLine T) = z := h
  rw [← e]
  refine (invariant _ _ _ _ m.pt).trans ?_
  refine fiber_count (graph T).point (graph T).line _ (points T) (graph T).unique
    (fun _ _ k => point_inj (congrArg Subtype.val k)) ?_ ?_
  · intro f hf
    obtain ⟨a,ha⟩ := mem_orbit_iff.mp f.property
    have fix : a • axes K 2 = axes K 2 :=
      (congrArg Prod.fst ha).trans (congrArg Subtype.val hf)
    obtain ⟨x,hx⟩ := classify T a fix
    exact ⟨x,Subtype.ext ((congrArg Prod.snd ha).symm.trans hx)⟩
  · exact fun x => ⟨⟨_,point_exists T x⟩,rfl,rfl⟩

theorem octagon [Fintype (orbit (ambient T) (axes K 2,axes K 1))]
    [DecidableEq (orbit (ambient T) (axes K 2))]
    [DecidableEq (orbit (ambient T) (axes K 1))] :
    (graph T).LocalOrder (Nat.card K) :=
  ⟨⟨rootLine T⟩,left_regular T,right_regular T,fun z => ⟨(actionData T).apartment.gradingAt z⟩⟩

/-- The geometric family, including the smallest binary case. -/
theorem family : Geometry := by
  classical
  intro i
  let T := twist i
  let K := Binary i
  let L := orbit (ambient T) (axes K 2)
  let R := orbit (ambient T) (axes K 1)
  let E := orbit (ambient T) (axes K 2,axes K 1)
  let _ := Fintype.ofFinite L
  let _ := Fintype.ofFinite R
  let _ := Fintype.ofFinite E
  refine ⟨L,R,E,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,graph T,?_⟩
  rw [← binary_card]
  exact octagon T

theorem ree_tits : ReeTits 8 := family.ree

theorem exact_lower {C N f : ℕ} (n : 2^29 ≤ N) (hf : 2 ≤ f)
    (growth : N ≤ (C*f)^11) (cap : f ≤ N) : Witness N f (4^3*(16*loss C)^8) :=
  exact_order family n hf growth cap

end PartialEFT.Suzuki.Return
