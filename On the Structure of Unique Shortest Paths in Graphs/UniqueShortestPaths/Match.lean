import UniqueShortestPaths.Faces

/-! Match actual occurrences, then pass to a minimal nonempty collection
of matched face pairs closed under all ordinary side gluings. -/
noncomputable section
namespace UniqueShortestPaths
open Finset
open scoped Classical
variable {I V : Type*}

theorem Path.side_flow (e : Arc V) (p : Path V) :
    p.flow e = ∑ j, if p.sides.get j = e.val then (1 : ℝ) else 0 := by
  rw [Path.sum_get _ (fun x => if x = e.val then (1 : ℝ) else 0)]
  induction p <;> simp_all [sides,flow,edge_apply,eq_comm]

theorem Path.proper_side {p : Path V} (h : p.Proper) (x : V × V) (hx : x ∈ p.sides) :
    x.1 ≠ x.2 := by
  induction p with
  | last => simp [sides] at hx
  | step a p ih =>
    rcases List.mem_cons.mp hx with rfl|hm
    · exact h.1
    exact ih h.2 hm

variable {P Q : I → Path V}

theorem label_card [Fintype I] (P : I → Path V) (e : Arc V) :
    (Fintype.card {s : Side P // label P s = e.val} : ℝ) = ∑ i, (P i).flow e := by
  rw [Fintype.card_subtype,← sum_boole,Fintype.sum_sigma]
  simp only [Path.side_flow,label]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
  split
  · exact ite_eq_left (by assumption)
  · exact ite_eq_right (by assumption)

theorem match_occurrences [Fintype I] (hp : ∀ i, (P i).Proper) (hq : ∀ i, (Q i).Proper)
    (he : ∑ i, (P i).flow = ∑ i, (Q i).flow) :
    ∃ m : Side P ≃ Side Q, ∀ s, label P s = label Q (m s) := by
  have h (x : V × V) : Fintype.card {s : Side P // label P s = x} =
      Fintype.card {s : Side Q // label Q s = x} := by
    by_cases hn : x.1 ≠ x.2
    · let e : Arc V := ⟨x,hn⟩
      have hh := congrFun he e
      rw [Finset.sum_apply,Finset.sum_apply,← label_card,← label_card] at hh
      exact Nat.cast_injective (R := ℝ) hh
    have hz (R : I → Path V) (hr : ∀ i, (R i).Proper) :
        Fintype.card {s : Side R // label R s = x} = 0 := by
      apply Fintype.card_eq_zero_iff.mpr
      exact ⟨fun s => hn ((Path.proper_side (hr s.val.1) x)
        (by have hm : label R s.val ∈ (R s.val.1).sides := List.get_mem _ _; rwa [s.property] at hm))⟩
    exact (hz P hp).trans (hz Q hq).symm
  let e := fun x => Fintype.equivOfCardEq (h x)
  refine ⟨(Equiv.sigmaFiberEquiv (label P)).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv (label Q))),fun s => ?_⟩
  exact (e (label P s) ⟨s,rfl⟩).property.symm

namespace Pairing
def Closed (b : Pairing P Q) (A : Set I) :=
  ∀ s, s.1 ∈ A ↔ (b.matchSide s).1 ∈ A

def Connected (b : Pairing P Q) := ∀ A, b.Closed A → A.Nonempty → ∀ i, i ∈ A

def cutEquiv (P : I → Path V) (A : Set I) :
    Side (fun i : A => P i.val) ≃ {s : Side P // s.1 ∈ A} where
  toFun s := ⟨⟨s.1.val,s.2⟩,s.1.property⟩
  invFun s := ⟨⟨s.val.1,s.property⟩,s.val.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def restrict (b : Pairing P Q) (A : Set I) (ha : b.Closed A) :
    Pairing (fun i : A => P i.val) (fun i : A => Q i.val) where
  start i := b.start i.val
  finish i := b.finish i.val
  matchSide := (cutEquiv P A).trans
    ((b.matchSide.subtypeEquiv (p := fun s : Side P => s.1 ∈ A) (q := fun s : Side Q => s.1 ∈ A) ha).trans
      (cutEquiv Q A).symm)
  same s := b.same ⟨s.1.val,s.2⟩

theorem component [Finite I] [Nonempty I] (b : Pairing P Q) :
    ∃ (A : Set I) (ha : b.Closed A), A.Nonempty ∧ (b.restrict A ha).Connected := by
  let S : Set (Set I) := {A | b.Closed A ∧ A.Nonempty}
  have hS : S.Nonempty := ⟨Set.univ,fun _ => Iff.rfl,Set.univ_nonempty⟩
  obtain ⟨A,ha,hm⟩ := S.toFinite.exists_minimal hS
  refine ⟨A,ha.1,ha.2,?_⟩
  intro B hB hne i
  let C := Subtype.val '' B
  have hsub : C ⊆ A := by rintro _ ⟨x,_,rfl⟩; exact x.property
  have hc : b.Closed C := by
    intro s
    by_cases hs : s.1 ∈ A
    · have ht := (ha.1 s).mp hs
      have he (j : I) (hj : j ∈ A) : j ∈ C ↔ (⟨j,hj⟩ : A) ∈ B := by
        exact ⟨by rintro ⟨k,hk,rfl⟩; exact hk,fun h => ⟨_,h,rfl⟩⟩
      rw [he _ hs,he _ ht]
      exact hB ⟨⟨s.1,hs⟩,s.2⟩
    exact iff_of_false (fun h => hs (hsub h)) (fun h => hs ((ha.1 s).mpr (hsub h)))
  have hrev : A ⊆ C := hm (show C ∈ S from ⟨hc,hne.image _⟩) hsub
  obtain ⟨j,hj,hij⟩ := hrev i.property
  exact (Subtype.ext hij : j = i) ▸ hj
end Pairing
end UniqueShortestPaths
