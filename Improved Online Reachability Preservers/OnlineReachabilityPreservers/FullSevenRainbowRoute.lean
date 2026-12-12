import OnlineReachabilityPreservers.FullSevenForcedTurns

/-! A route using each row at most once gives a bridge even when
vertices repeat. Trim a closed prefix whenever prepending a step. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.OpenTurn
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [DecidableEq V] {rows : I → List V}

def Route (rows : I → List V) (x y : V) (S : List I) : Prop :=
  ∃ (l : ℕ) (v : ℕ → V) (r : ℕ → I), l ≤ S.length ∧ v 0 = x ∧ v l = y ∧
    (∀ i j, i < j → j ≤ l → v i ≠ v j) ∧
    (∀ i j, i < j → j < l → r i ≠ r j) ∧
    ∀ i < l, r i ∈ S ∧ Before rows (r i) (v i) (v (i+1))

variable {A R : I} {x y z : V} {S : List I}

theorem one (xy : Before rows A x y) : Route rows x y [A] := by
  refine ⟨1,(fun i => if i = 0 then x else y),fun _ => A,le_rfl,rfl,rfl,?_,?_,?_⟩
  · intro i j lt h
    interval_cases j <;> interval_cases i
    exact listBefore_ne xy
  · intro i j lt h
    omega
  intro i h
  interval_cases i
  exact ⟨by simp,xy⟩

theorem pref (step : x = y ∨ Before rows A x y) (tail : Route rows y z S)
    (fresh : A ∉ S) : Route rows x z (A::S) := by
  obtain ⟨l,v,r,fit,start,last,vs,rs,steps⟩ := tail
  by_cases old : ∃ k ≤ l, v k = x
  · obtain ⟨k,hk,h⟩ := old
    refine ⟨l-k,fun i => v (k+i),fun i => r (k+i),by simp; omega,h,?_,?_,?_,?_⟩
    · simpa only [Nat.add_sub_of_le hk]
    · exact fun i j lt h => vs _ _ (by omega) (by omega)
    · exact fun i j lt h => rs _ _ (by omega) (by omega)
    intro i h
    obtain ⟨a,b⟩ := steps (k+i) (by omega)
    exact ⟨List.mem_cons_of_mem _ a,by simpa only [Nat.add_assoc] using b⟩
  have xy := step.resolve_left fun eq => old ⟨0,Nat.zero_le _,start.trans eq.symm⟩
  refine ⟨l+1,fun i => Nat.casesOn i x v,fun i => Nat.casesOn i A r,
    Nat.succ_le_succ fit,rfl,last,?_,?_,?_⟩
  · intro i j lt h
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero => exact fun e => old ⟨j,by omega,e.symm⟩
      | succ i => exact vs i j (by omega) (by omega)
  · intro i j lt h
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        change A ≠ r j
        intro e
        exact fresh (e.symm ▸ (steps j (by omega)).1)
      | succ i => exact rs i j (by omega) (by omega)
  intro i h
  cases i with
  | zero =>
    change A ∈ A::S ∧ Before rows A x (v 0)
    rw [start]
    exact ⟨by simp,xy⟩
  | succ i =>
    obtain ⟨a,b⟩ := steps i (by omega)
    exact ⟨List.mem_cons_of_mem _ a,b⟩

theorem clash (free : BridgeFree (Before rows) 7) (direct : Before rows R x y)
    (route : Route rows x y S) (avoid : R ∉ S) (small : S.length ≤ 6) : False := by
  obtain ⟨l,v,r,fit,start,last,vs,rs,steps⟩ := route
  cases l with
  | zero => exact listBefore_ne direct (start.symm.trans last)
  | succ d =>
    refine (free (show d+2 ≤ 7 by omega)).false
      ⟨fun i => v i.val,fun i => r i.val,R,?_,?_,?_,?_,fun i => (steps i.val i.isLt).2⟩
    · intro i j h
      rcases lt_trichotomy i j with lt|eq|gt
      · exact (vs i.val j.val lt (by omega) h).elim
      · exact eq
      exact (vs j.val i.val gt (by omega) h.symm).elim
    · intro i j h
      rcases lt_trichotomy i j with lt|eq|gt
      · exact (rs i.val j.val lt j.isLt h).elim
      · exact eq
      exact (rs j.val i.val gt i.isLt h.symm).elim
    · intro i h
      exact avoid (h.symm ▸ (steps i.val i.isLt).1)
    simpa only [Fin.val_zero,Fin.val_last,start,last] using direct

end OnlineReachabilityPreservers.OpenTurn
