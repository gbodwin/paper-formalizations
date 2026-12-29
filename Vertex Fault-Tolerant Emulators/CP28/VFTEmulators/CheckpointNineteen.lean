import VFTEmulators.ScanPosition
namespace VFTEmulators.Gadget
open Finset N FilterFan
open scoped Classical ENNReal
noncomputable section
variable {m p d b : ℕ} (J : Net m) (R : Finset (Coin (N m p)))

variable (b : ℕ) (c : PathCoins (N m p) d)
theorem algorithm2_exact (big : 3*m+6 < b) :
    let l := schedule (input J p) (W J)
    let A := draws (fun e => l.idxOf e) c
    let state := fun q => (replay J A q, trimDiag (mix A (replay J A q).toFinset))
    (∀ q, List.IsPrefix q l → run J b c q = state q) ∧
    algorithm2 (input J p) (W J) 3 3 b d c = (state l).2 := by
  intro l A state
  have yes (q) (pr : List.IsPrefix q l) : run J b c q = state q := by
    obtain ⟨eq,f⟩ := (literal J b c big).1 q pr
    have sub : q.toFinset ⊆ input J p := fun i h => ((VFTEmulators.ordered _ (W J)).2.2 i).mp (pr.subset (List.mem_toFinset.mp h))
    exact Prod.ext eq (exactGraph f (loopFree J b c sub))
  exact ⟨yes,congrArg Prod.snd (yes l (List.prefix_refl _))⟩

theorem exactPrefix (big : 3*m+6 < b) (e : Sym2 (N m p)) (h : e ∈ input J p) :
    (∃ l, queue J p = front J p e ++ e :: l) ∧
    (pastState J b c e).1.toFinset = prior J (picked J c) e ∧
    (pastState J b c e).2 = trimDiag (H J (picked J c) e) ∧
    (Gate J (pastState J b c e).2 e ↔ e ∈ span J (picked J c)) ∧
    policy J b c e = chosen J (picked J c) e := by
  have ready1 := allReady J b c big e
  exact ⟨actualPrefix J h,history J b c big e,exactGraph ready1 (loopFree J b c (firstPart J e).2.1),
    transition J b c h ready1,congrFun (faultEq J b c big) e⟩

theorem exactFinal (big : 3*m+6 < b) :
    queue J p = front J p (last m p) ++ [last m p] ∧
    (pastState J b c (last m p)).1 = hist J (picked J c) ∧
    (run J b c (queue J p)).1.toFinset = span J (picked J c) ∧
    (run J b c (queue J p)).2 = trimDiag (mix (draws (rank J) c) (span J (picked J c))) ∧
    ∀ τ, counter J b c τ = mass J (picked J c) τ b := by
  exact ⟨terminal _ _ J,sequenceEq J b c big,finalSpan J b c big,
    exactGraph (simulation J b c big).2.2.2.2 (loopFree J b c (queueInitial J).2.1),
    counterEq J b c big⟩

end
end VFTEmulators.Gadget
