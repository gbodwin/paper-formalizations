import OnlineReachabilityPreservers.BayTrace

/-! A return across a long path is simple. Keep one such return at
a time. The two ends of a block need not use the same restriction. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Bay
open River MixedBlock Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {rows cut : Fin p → List (Fin n)} {T : Fin p → Finset (Fin n)}

theorem trace_return (ss : ∀ i, (rows i).Nodup) (meet : WideMeet rows W)
    (safe : WideSafe rows W) (free : BridgeFree (Before rows) 8)
    {i x y B C D} (long : W < (rows i).length) (yx : Before rows i y x)
    (ret : EightReturn rows i x y B C D) :
    ∃ cut, Trace rows cut W ∧ EightReturn cut i x y B C D := by
  obtain ⟨hy,ib,ic,id,u,v,xu,uv,vy⟩ := ret
  have yx' := listBefore_ne yx
  have xv : x ≠ v := by
    rintro rfl
    exact yx' (meet long id hy vy.2.1 yx.2.1 vy.1)
  have yu : y ≠ u := by
    rintro rfl
    exact yx' (meet long ib hy xu.2.1 yx.2.1 xu.1)
  have bc : B ≠ C := by
    rintro rfl
    exact safe long yx (show Before rows B x v from ⟨xu.1,uv.2.1,xu.2.2.trans uv.2.2⟩) vy
  have cd : C ≠ D := by
    rintro rfl
    exact safe long yx xu (show Before rows C u y from ⟨uv.1,vy.2.1,uv.2.2.trans vy.2.2⟩)
  have bd : B ≠ D := by
    rintro rfl
    exact yx' (meet long ib hy vy.2.1 yx.2.1 xu.1)
  let F (j : Fin p) (a b : Fin n) :=
    (j = B ∧ a = x ∧ b = u) ∨ (j = C ∧ a = u ∧ b = v) ∨ (j = D ∧ a = v ∧ b = y)
  let rank (a : Fin n) : ℕ := if a = x then 0 else if a = u then 1 else if a = v then 2 else 3
  have steps : ∀ ⦃j a b⦄, F j a b → Before rows j a b := by
    rintro j a b (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)
    · exact xu
    · exact uv
    · exact vy
  have single : ∀ ⦃j a b c d⦄, (rows j).length ≤ W → F j a b → F j c d → a = c ∧ b = d := by
    intro j a b c d _ h k
    rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
      rcases k with ⟨e,rfl,rfl⟩|⟨e,rfl,rfl⟩|⟨e,rfl,rfl⟩ <;> first | exact ⟨rfl,rfl⟩ | contradiction | exact (bc e.symm).elim | exact (bd e.symm).elim | exact (cd e.symm).elim
  have inc : ∀ ⦃j a b⦄, F j a b → rank a < rank b := by
    rintro j a b (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩) <;>
      simp [rank,(listBefore_ne xu).symm,xv.symm,(listBefore_ne uv).symm,yx',yu,(listBefore_ne vy).symm]
  obtain ⟨cut,h,keep⟩ := trace_of_steps ss meet free safe F steps single rank inc
  exact ⟨cut,h,by rw [h.keep _ long];exact hy,ib,ic,id,u,v,keep (.inl ⟨rfl,rfl,rfl⟩),
    keep (.inr (.inl ⟨rfl,rfl,rfl⟩)),keep (.inr (.inr ⟨rfl,rfl,rfl⟩))⟩

theorem Trace.crossing (h : Trace rows cut W) (ss : ∀ i, (rows i).Nodup)
    {i x} (hx : x ∈ cut i) (e : Crossing cut W i x) : Crossing rows W i x := by
  have lt := List.idxOf_lt_length_iff.mpr hx
  have long : W < (rows i).length := by
    by_contra! small
    have bound := lt.trans_le ((h.sub i).length_le.trans small)
    have := Quay.first e
    rw [Nat.div_eq_of_lt bound] at this
    omega
  obtain ⟨y,B,C,D,⟨m,b,c,d,u,v,f,g,k⟩,lo⟩ := e
  rw [h.keep i long] at lo
  exact ⟨y,B,C,D,⟨(h.sub i).subset m,b,c,d,u,v,h.up ss f,h.up ss g,h.up ss k⟩,lo⟩

end OnlineReachabilityPreservers.Bay
