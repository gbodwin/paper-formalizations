import EncodePackedRequest

namespace GreedyShortcuts.ChainCoverFlow.WordCodec

open WordRAM

private def tapeAt (k : ℕ) : Expr := .bin .add (.reg 0) (.const k)

/-- Write one field's tag, magnitude, and sign to its tape, and write its
magnitude to the separate buffer scanned for the request header. -/
def writeRequestField : Stmt :=
  .seq (.store (.reg 0) (.reg 2))
    (.seq (.store (tapeAt 1) (.reg 3))
      (.seq (.store (tapeAt 2) (.reg 4)) (.store (.reg 1) (.reg 3))))

theorem writeRequestField_runs {w tape mags tag magnitude sign pos : ℕ} {host : Program}
    {bits : ℕ → Bool} {mem : ℕ → ℕ} (hFit : tape+3 ≤ 2^w)
    (hSeparate : mags < tape ∨ tape+3 ≤ mags) :
    ∃ finish, Runs w host bits writeRequestField
      (startState [tape,mags,tag,magnitude,sign] mem pos) .normal finish 19 ∧
      ListAt finish.mem tape [tag,magnitude,sign] ∧ finish.mem mags = magnitude ∧
      (∀ a, (a < tape ∨ tape+3 ≤ a) → a ≠ mags → finish.mem a = mem a) ∧ finish.pos = pos := by
  let initial := startState [tape,mags,tag,magnitude,sign] mem pos
  let updated := Function.update (Function.update (Function.update (Function.update mem tape tag)
    (tape+1) magnitude) (tape+2) sign) mags magnitude
  let finish := {initial with mem := updated}
  have h₁ : 1 < 2^w := by omega
  have h₂ : 2 < 2^w := by omega
  have hTape₁ : tape+1 < 2^w := by omega
  have hTape₂ : tape+2 < 2^w := by omega
  refine ⟨finish,⟨5,?_⟩,?_,by simp [finish,updated],?_,rfl⟩
  · simp [exec,writeRequestField,tapeAt,initial,startState,Expr.eval,BinOp.eval,Expr.size,
      h₁,h₂,hTape₁,hTape₂,finish,updated]
  · intro i hi
    have hi₀ : i < 3 := hi
    change updated (tape+i) = _
    unfold updated
    rw [Function.update_of_ne (by omega : tape+i ≠ mags)]
    interval_cases i <;> simp
  · intro a ha hMags
    change updated a = mem a
    unfold updated
    rw [Function.update_of_ne hMags,Function.update_of_ne (by omega : a ≠ tape+2),
      Function.update_of_ne (by omega : a ≠ tape+1),Function.update_of_ne (by omega : a ≠ tape)]

end GreedyShortcuts.ChainCoverFlow.WordCodec
