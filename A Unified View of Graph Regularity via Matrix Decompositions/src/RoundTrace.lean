import GateIndex
namespace GraphRegularity.Gate
def Within {S : Type} (f : S → Option S) (n : ℕ) (x y : S) :=
  ∃ k ≤ n, Trace f k x y
namespace Within
variable {S T : Type} {f : S → Option S} {g : T → Option T} {x y z : S} {n m : ℕ}
theorem exactT (h : Trace f n x y) : Within f n x y := ⟨n,le_rfl,h⟩
theorem mono (h : Within f n x y) (e : n ≤ m) : Within f m x y := by
  obtain ⟨k,hk,t⟩ := h
  exact ⟨k,hk.trans e,t⟩
theorem cons (e : f x = some y) (h : Within f n y z) : Within f (n+1) x z := by
  obtain ⟨k,hk,t⟩ := h
  exact ⟨_,Nat.succ_le_succ hk,.cons e t⟩
theorem one (e : f x = some y) : Within f 1 x y := exactT (.cons e (.refl _))
theorem trans (h : Within f n x y) (u : Within f m y z) : Within f (n+m) x z := by
  obtain ⟨k,hk,t⟩ := h
  obtain ⟨l,hl,v⟩ := u
  exact ⟨_,Nat.add_le_add hk hl,t.trans v⟩
theorem lift (h : Within f n x y) (i : S → T)
    (e : ∀ a b, f a = some b → g (i a) = some (i b)) : Within g n (i x) (i y) := by
  obtain ⟨k,hk,t⟩ := h
  exact ⟨k,hk,t.lift i e⟩
theorem run (h : Within f n x y) (e : f y = none) : (Trace.advance f)^[n] x = y := by
  obtain ⟨k,hk,t⟩ := h
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm,Function.iterate_add_apply,t.run]
  exact Function.iterate_fixed (by simp [Trace.advance,e]) l
theorem fromRun (h : (Trace.advance f)^[n] x = y) : Within f n x y := by
  induction n generalizing x with
  | zero => exact exactT (h ▸ Trace.refl x)
  | succ n ih =>
    rw [Function.iterate_succ_apply,Trace.advance] at h
    cases e : f x with
    | none => rw [e] at h; exact (ih h).mono (Nat.le_succ _)
    | some z => rw [e] at h; exact cons e (ih h)
end Within
end GraphRegularity.Gate
