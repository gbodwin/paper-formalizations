import OnlineReachabilityPreservers.FullSevenOpenTurnEnds

/-! Two earlier returns through open triangles cannot both miss
the original pair of rows, even with repeated intersections. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.OpenTurn
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [DecidableEq V] {rows : I → List V}
    {P Q T A B C D : I} {x y z a b u v : V}

theorem open_forced_turn (free : BridgeFree (Before rows) 7)
    (pq : P ≠ Q) (pt : P ≠ T) (qt : Q ≠ T)
    (ta : T ≠ A) (tb : T ≠ B) (ab : A ≠ B)
    (qc : Q ≠ C) (qd : Q ≠ D) (cd : C ≠ D)
    (yx : Before rows P y x) (xz : Before rows Q x z) (zy : Before rows T z y)
    (ya : Before rows A y a) (au : Before rows B a u)
    (uz : u = z ∨ Before rows T u z)
    (zb : Before rows C z b) (bv : Before rows D b v)
    (vx : v = x ∨ Before rows Q v x)
    (zp : z ∉ rows P) (yq : y ∉ rows Q) (yb : y ∉ rows B)
    (at' : a ∉ rows T) (zd : z ∉ rows D) :
    (A = P ∧ B = Q) ∨ (C = T ∧ D = P) := by
  have pb : P ≠ B := fun e => yb (e ▸ yx.1)
  have pc : P ≠ C := fun e => zp (e.symm ▸ zb.1)
  have aq : A ≠ Q := fun e => yq (e ▸ ya.1)
  have td : T ≠ D := fun e => zd (e ▸ zy.1)
  by_cases dp : D = P
  · subst D
    exact .inr ⟨final_row free pt pc zy zb yx bv,rfl⟩
  by_cases bq : B = Q
  · subst B
    exact .inl ⟨middle_row free pq aq yx ya au xz,rfl⟩
  have vz : Before rows Q v z := by
    rcases vx with rfl|vx
    · exact xz
    exact chain vx xz
  have ac : A ≠ C := by
    rintro rfl
    rcases compareOn ya.1 zb.1 with yz|e|zy'
    · exact clash free yx (pref (.inr (chain yz zb)) (pref (.inr bv) (last vx)
        (by freshRows)) (by freshRows)) (by freshRows) (by simp)
    · exact listBefore_ne zy e.symm
    exact clash free zy (one zy') (by freshRows) (by simp)
  have ad : A ≠ D := by
    rintro rfl
    rcases compareOn ya.1 bv.2.1 with yv|e|vy
    · exact clash free yx (pref (.inr yv) (last vx) (by freshRows)) (by freshRows) (by simp)
    · exact yq (e.symm ▸ vz.1)
    exact clash free vz (pref (.inr (chain vy ya)) (pref (.inr au) (last uz)
        (by freshRows)) (by freshRows)) (by freshRows) (by simp)
  have close {S : List I} (path : Route rows a x S)
      (noP : P ∉ S) (noA : A ∉ S) (size : S.length ≤ 5) : False := by
    by_cases ap : A = P
    · subst A
      exact clash free (start_before free pq pt pb (Ne.symm bq) qt tb yx xz ya au uz)
        path noP (by omega)
    exact clash free yx (pref (.inr ya) path noA) (by simp [Ne.symm ap,noP]) (by simp; omega)
  have bc : B ≠ C := by
    rintro rfl
    rcases compareOn au.1 zb.1 with az|e|za
    · exact close (pref (.inr (chain az zb)) (pref (.inr bv) (last vx)
        (by freshRows)) (by freshRows)) (by freshRows) (by freshRows) (by simp)
    · exact at' (e.symm ▸ zy.1)
    exact clash free za (pref (.inr zy) (one ya) (by freshRows)) (by freshRows) (by simp)
  have bd : B ≠ D := by
    rintro rfl
    rcases compareOn au.1 bv.2.1 with av|e|va
    · exact close (pref (.inr av) (last vx) (by freshRows)) (by freshRows) (by freshRows) (by simp)
    · subst v
      exact clash free vz (pref (.inr au) (last uz) (by freshRows)) (by freshRows) (by simp)
    exact clash free vz (pref (.inr (chain va au)) (last uz) (by freshRows)) (by freshRows) (by simp)
  by_cases tc : T = C
  · subst C
    have ub : Before rows T u b := by
      rcases uz with rfl|uz
      · exact zb
      exact chain uz zb
    exact (close (pref (.inr au) (pref (.inr ub) (pref (.inr bv) (last vx)
        (by freshRows)) (by freshRows)) (by freshRows)) (by freshRows) (by freshRows) (by simp)).elim
  exact (close (pref (.inr au) (pref uz (pref (.inr zb) (pref (.inr bv) (last vx)
        (by freshRows)) (by freshRows)) (by freshRows)) (by freshRows)) (by freshRows) (by freshRows) (by simp)).elim

end OnlineReachabilityPreservers.OpenTurn
