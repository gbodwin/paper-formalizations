import VeryFaulty.Scope
import VeryFaulty.Literal

namespace VeryFaulty.Diagnostics.Ownership
open VeryFaulty.Unit Finset
abbrev Y (_ : Fin 1) : V := 4
abbrev y (_ : Bool) : Fin 1 := 0

theorem meets :
    Ownership K X Y id y 3 1 block := by
  refine ⟨?_,?_,?_,original,fun i => far i i⟩
  · unfold Clean
    decide
  · exact fun i _ => (counterexample.2.2 i).2.1
  · intro i j e
    revert i j e
    decide

theorem interaction :
    Ownership K X Y id y 3 1 block ∧
    ¬Code (pruning K block) X Y id y 3 1 := by
  refine ⟨meets,?_⟩
  intro h
  have p := meets.iff_code.mp h true
  have hh : pruning K block (fun i => decide (i = true)) ⊆ K \ block false := by
    intro e he
    obtain ⟨hk,m⟩ := (pruning_iff _ _ _).mp he
    exact mem_sdiff.mpr ⟨hk,fun h' => by have := m false h'; contradiction⟩
  exact (show ¬4 ≤ 3 by decide) (far false true 3 (p.mono hh))

end VeryFaulty.Diagnostics.Ownership
