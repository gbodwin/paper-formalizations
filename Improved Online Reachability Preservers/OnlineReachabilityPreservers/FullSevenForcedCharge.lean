import OnlineReachabilityPreservers.FullSevenForcedCover

/-! Assign each triangle two different terminal incidences that determine it. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
local notation "Before" => SourceAudit.BeforeIn
namespace ForcedTurn
variable {I V : Type*} [DecidableEq I] [DecidableEq V] {rows : I → List V}

def corners (P Q T : I) (y x z : V) : Finset (I × V) :=
  {(P,y),(P,x),(Q,x),(Q,z),(T,z),(T,y)}

theorem rotate (P Q T : I) (y x z : V) :
    corners P Q T y x z = corners T P Q z y x := by
  ext
  simp only [corners,mem_insert,mem_singleton]
  tauto

theorem distinct
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j →
      y ∈ rows i → y ∈ rows j → x = y)
    {P Q T : I} {x y z : V}
    (yx : Before rows P y x) (xz : Before rows Q x z) (zy : Before rows T z y) : P ≠ Q := by
  rintro rfl
  by_cases h : P = T
  · subst T
    exact (yx.2.2.trans (xz.2.2.trans zy.2.2)).false
  exact listBefore_ne zy (unique h xz.2.1 zy.1 yx.1 zy.2.1)

theorem charge_function [Fintype I] [Fintype V] [Nonempty V]
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j →
      y ∈ rows i → y ∈ rows j → x = y)
    (free : BridgeFree (Before rows) 7) :
    ∃ F : I × V → Finset (I × V), ∀ ⦃P Q T y x z⦄,
      Before rows P y x → Before rows Q x z → Before rows T z y →
      F (T,y) = corners P Q T y x z ∨ F (Q,z) = corners P Q T y x z := by
  classical
  have cross (i j : I) : ∃ v : V, ∀ w ∈ rows i, w ∈ rows j → i ≠ j → v = w := by
    by_cases h : ∃ a, a ∈ rows i ∧ a ∈ rows j
    · obtain ⟨a,ha,hb⟩ := h
      exact ⟨a,fun _ hi hj ne => unique ne ha hb hi hj⟩
    exact ⟨Classical.arbitrary _,fun w hi hj _ => (h ⟨w,hi,hj⟩).elim⟩
  choose meet atMeet using cross
  obtain ⟨land,B,C,spec⟩ := exists_seven_landing rows
  let F (a : I × V) := corners (B a.1 a.2) (C a.1 a.2) a.1 a.2
    (meet (B a.1 a.2) (C a.1 a.2)) (meet (C a.1 a.2) a.1)
  have pick {P Q T : I} {x y z : V} (p : Before rows P y x)
      (q : Before rows Q x z) (t : Before rows T z y) :
      ∃ a, T ≠ B T y ∧ T ≠ C T y ∧ Before rows (B T y) y a ∧
        Before rows (C T y) a (land T y) ∧
        (land T y = z ∨ Before rows T (land T y) z) := by
    have ret : SevenReturn rows T y z P Q :=
      ⟨t.1,distinct (@unique) t p q,(distinct (@unique) q t p).symm,x,p,q⟩
    obtain ⟨hit,which,_,least⟩ := spec T y t.2.1
    have le := least z P Q ret
    rcases which with eq | back
    · rw [eq] at le
      exact (t.2.2.not_ge le).elim
    obtain ⟨_,tb,tc,a,ya,au⟩ := back
    refine ⟨a,tb,tc,ya,au,?_⟩
    rcases le.eq_or_lt with eq|lt
    · exact .inl ((List.idxOf_inj hit).mp eq)
    exact .inr ⟨hit,t.1,lt⟩
  have decode {P Q T : I} {x y z : V} (p : Before rows P y x)
      (q : Before rows Q x z) (t : Before rows T z y) (eq : B T y = P ∧ C T y = Q) :
      F (T,y) = corners P Q T y x z := by
    simp only [F,eq.1,eq.2,atMeet P Q x p.2.1 q.1 (distinct (@unique) p q t),
      atMeet Q T z q.2.1 t.1 (distinct (@unique) q t p)]
  refine ⟨F,?_⟩
  intro P Q T y x z p q t
  obtain ⟨a,ta,tb,ya,au,uz⟩ := pick p q t
  obtain ⟨b,qc,qd,zb,bv,vx⟩ := pick t p q
  rcases fullSeven_forced_turn (@unique) free (distinct (@unique) p q t)
      (distinct (@unique) t p q).symm (distinct (@unique) q t p)
      ta tb qc qd p q t ya au uz zb bv vx with h|h
  · exact .inl (decode p q t h)
  exact .inr ((decode t p q h).trans (rotate ..).symm)

end ForcedTurn
end OnlineReachabilityPreservers
