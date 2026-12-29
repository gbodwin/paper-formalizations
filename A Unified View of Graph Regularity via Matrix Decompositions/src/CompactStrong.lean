import CompactGraph
namespace GraphRegularity.Gate.Compact.Graph
open Machine Addr Cost
variable {α : Type} {n b U : ℕ} {A : MatrixQ n} {C ε : ℚ} {q : OracleQ n}
theorem execute [NeZero n] {o : Weak.Port α} (ho : Weak.Interface o q (Calib.bits n b) U)
    (ha : WL.Sized b A) (hc : Bits b (C:ℝ)) (he : Bits b (ε:ℝ)) :
    let w := Calib.width n b
    let Y := Occ.literal (Equiv.refl _) q U A true C ε
    ∃ f z m g, (Trace.advance (step o))^[cost n b U]
      (start α n w (Depth.width b) (Compact.pack (Launch.fields n C ε))
        (Compact.pack (matrix A)) (Compact.pack [1,ε])) =
      .active (.run (.done n f (GraphOut.labels f Y.partition) (GraphOut.tables w Y) z m g)) := by
  intro w Y
  let h := Compact.pack (Launch.fields n C ε)
  let m := Compact.pack (matrix A)
  let t := Calib.tableE b ε
  have a : ∀ x ∈ [1,ε], Fits (Depth.width b) (rep x) := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · exact fits_bits WL.oneBit
    · exact fits_bits (he.mono (Nat.le_add_left _ _))
  have d := (Compact.execute _ a).lift (g:=step o) (.depth n w h m)
    (by intro i j e;simp only [step,e])
  have u := wipe o n w (Depth.width b) h m t
  have l := ((Calib.larger n b).trans (Weak.roomInput n _)).trans (Weak.roomScore n _)
  have v := prepare (init α t) (Launch.step o) _ A (header n hc he) (matrix_fit A ha l)
  obtain ⟨f,z,p,g,r⟩ := Launch.machine ho ha hc he
  have c := (Within.fromRun r).lift (g:=next (init α t) (Launch.step o)) PairState.run
    (by intro i j e;simp only [next,e,Option.map_some])
  have s := (v.trans c).lift (g:=step o) (lift t) (transfer o t)
  exact ⟨f,z,p,g,(d.trans (.cons rfl (u.trans s))).run rfl⟩
theorem tariff (n b U : ℕ) : cost n b U = cost n b 0 + n*(n*n*U) := by
  unfold cost
  rw [Launch.tariff n b U]
  ring
end GraphRegularity.Gate.Compact.Graph
