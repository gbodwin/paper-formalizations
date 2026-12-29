import LinkLoopless
namespace GraphRegularity.Gate.Trial.Partition
open Machine Addr Cost
variable {n b U κ k : ℕ} {A : MatrixQ n} {C ε : ℚ}
variable {α : Type} {o : Weak.Port α} {q : OracleQ n}
section
variable {S : Type} {f : S → Option S} {x y : S}
def stop (f : S → Option S) (p : S → Bool) (s : S) := if p s then none else f s
theorem front (p : S → Bool) (bad : S → Bool) (h : Within f n x y) (z : bad y = false)
    (closed : ∀ u v, f u = some v → (bad u || p u) = true → bad v = true) :
    Within (stop f p) n x y := by
  obtain ⟨m,hm,t⟩ := h
  suffices a : bad x = false ∧ Trace (stop f p) m x y from ⟨m,hm,a.2⟩
  clear hm
  induction t with
  | refl => exact ⟨z,.refl _⟩
  | @cons x y z n e _ ih =>
    obtain ⟨u,v⟩ := ih ‹_›
    have a : (bad x || p x) = false := Bool.eq_false_iff.mpr (fun a => by
      have := closed x y e a
      simp [u] at this)
    simp only [Bool.or_eq_false_iff] at a
    exact ⟨a.1,.cons (by rw [stop,a.2];exact e) v⟩
end
end GraphRegularity.Gate.Trial.Partition
