import BitBound
namespace GraphRegularity.Occ.Stack

theorem splitRow (x y : List Bool) (p q : Tape) (h : row x ++ p = row y ++ q) :
    x = y ∧ p = q := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [row]
  | cons b x ih =>
    cases y with
    | nil => simp [row] at h
    | cons d y =>
      change some b::(row x ++ p) = some d::(row y ++ q) at h
      obtain ⟨g,e⟩ := List.cons.inj h
      obtain ⟨u,v⟩ := ih y e
      rw [Option.some.inj g,u,v]
      simp

theorem tape_inj : Function.Injective tape := by
  intro xs ys h
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => cases y <;> simp [tape,row] at h
  | cons x xs ih =>
    cases ys with
    | nil => cases x <;> simp [tape,row] at h
    | cons y ys =>
      have t : ∀ u us, tape (u::us) = row u ++ tape us := by simp [tape]
      rw [t,t] at h
      obtain ⟨a,b⟩ := splitRow _ _ _ _ h
      rw [a,ih b]

theorem faithful {n : ℕ} : Function.Injective (encodePart (n:=n)) := by
  intro P Q h
  have t : code P = code Q := List.reverse_injective (tape_inj h)
  have k : P.k = Q.k := by simpa [code] using congrArg List.length t
  cases P with
  | mk a f _ =>
    cases Q with
    | mk b g _ =>
      change a=b at k
      subst b
      have eq : f = g := by
        funext i
        have e := List.map_inj_left.mp t (g i) (List.mem_finRange _)
        have u := List.map_inj_left.mp e i (List.mem_finRange _)
        simpa using u
      subst g; rfl

end GraphRegularity.Occ.Stack
