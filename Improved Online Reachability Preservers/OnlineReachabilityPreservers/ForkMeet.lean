import OnlineReachabilityPreservers.ForkReserve

/-! Two routes from a common start cannot reach an external row
using different second rows. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Fork
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [DecidableEq V] {rows : I → List V} {h : ℕ}
  {i j a b c : I} {x y z w v : V}

def Linear (rows : I → List V) : Prop :=
  ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y

theorem meet_ordered (free : BridgeFree (Before rows) (h+5)) (one : Linear rows)
    (ij : i ≠ j) (ab : a ≠ b) (xy : Before rows i x y) (yz : Before rows j y z)
    (xw : Locked rows a x w) (wv : Before rows b w v)
    {e : List I} (tail : Route rows z v e) (nd : e.Nodup) (size : e.length ≤ 1)
    (oi : i ∉ e) (oj : j ∉ e) (oa : a ∉ e) (ob : b ∉ e) : j = b := by
  by_contra jb
  have ib : i ≠ b := by
    rintro rfl
    exact listBefore_ne xw.1 (one ab.symm xy.1 xw.1.1 wv.1 xw.1.2.1)
  have ja : j ≠ a := by
    rintro rfl
    exact listBefore_ne xy (one ij xy.1 xw.1.1 xy.2.1 yz.1)
  have rest := Route.cons yz tail
  have nr := List.nodup_cons.mpr ⟨oj,nd⟩
  have br : b ∉ j::e := by simp [Ne.symm jb,ob]
  by_cases ia : i = a
  · subst a
    by_cases same : w = y
    · subst w
      exact rest.forbidden nr br wv (by simp; omega) free
    rcases listBefore_total (paths := rows) (i := i) xw.1.2.1 xy.2.1 same with wy|yw
    · exact (Route.cons wy rest).forbidden (List.nodup_cons.mpr ⟨by simp [ij,oi],nr⟩)
        (by simp [Ne.symm ib,Ne.symm jb,ob]) wv (by simp; omega) free
    exact xw.2 (.inr xy) ab wv rest nr (by simp [ij,oi]) br (by simp; omega)
  exact xw.2 (.inl rfl) ab wv (Route.cons xy rest)
    (List.nodup_cons.mpr ⟨by simp [ij,oi],nr⟩)
    (by simp [Ne.symm ia,Ne.symm ja,oa]) (by simp [Ne.symm ib,Ne.symm jb,ob]) (by simp; omega)

theorem meet (free : BridgeFree (Before rows) (h+5)) (one : Linear rows)
    (ij : i ≠ j) (ab : a ≠ b) (xy : Locked rows i x y) (yz : Before rows j y z)
    (xw : Locked rows a x w) (wv : Before rows b w v)
    (ci : c ≠ i) (cj : c ≠ j) (ca : c ≠ a) (cb : c ≠ b)
    (zc : z ∈ rows c) (vc : v ∈ rows c) : y = w ∧ z = v := by
  have jb : j = b := by
    by_cases same : z = v
    · subst v
      exact meet_ordered free one ij ab xy.1 yz xw wv (.nil _) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp)
    rcases listBefore_total (paths := rows) zc vc same with e|e
    · exact meet_ordered free one ij ab xy.1 yz xw wv (.single e) (by simp) (by simp)
        (by simpa using ci.symm) (by simpa using cj.symm)
        (by simpa using ca.symm) (by simpa using cb.symm)
    exact (meet_ordered free one ab ij xw.1 wv xy yz (.single e) (by simp) (by simp)
      (by simpa using ca.symm) (by simpa using cb.symm)
      (by simpa using ci.symm) (by simpa using cj.symm)).symm
  subst b
  refine ⟨?_,one cj zc yz.2.1 vc wv.2.1⟩
  by_contra ne
  have ia : i ≠ a := by
    rintro rfl
    exact ne (one ij xy.1.2.1 yz.1 xw.1.2.1 wv.1)
  rcases listBefore_total (paths := rows) yz.1 wv.1 ne with yw|wy
  · exact xy.2 (.inl rfl) ij yw (.single xw.1) (by simp)
      (by simpa using ia) (by simpa using ab.symm) (by simp)
  exact xw.2 (.inl rfl) ab wy (.single xy.1) (by simp)
    (by simpa using ia.symm) (by simpa using ij.symm) (by simp)

end OnlineReachabilityPreservers.Detour.Fork
