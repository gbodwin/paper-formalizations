import Spanning.FiniteBankRun

namespace Spanning.Memory.Register
open Sampling Sampling.Machine Bounds Random CPU Finset RAM
variable {n L R : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [FloorSemiring K] {ε : K}

def banksCall (hn : 2 ≤ n) (L R : ℕ) (a : Port.Tape n L R) (I : Input n) (u v : Vertex n) :=
  let t := Steps.run (allowance n L R) (banksStart hn L R a I)
  match t.1.join with
  | none => (false,4*t.2+3+1)
  | some x => (RAM.ordinaryAnswer x.code I u v,4*t.2+3+1+lookupCost n)

theorem banks_call (hn : 2 ≤ n) (h : Limits n L R) (a : Port.Tape n L R) (I : Input n)
    (u v : Vertex n) : banksCall hn L R a I u v = call hn L R a I u v := by
  simp only [banksCall,banks_start hn h,call,start_same hn h]
  cases (Steps.run (allowance n L R) (boot hn L R a I)).1.join <;> rfl

open Classical in
theorem banks_upper (hn : 2 ≤ n) (ep : 0 < ε) (es : ε < 1) :
    let L := Nat.clog 2 n
    let R := State.factor (resolution ε n) L
    let T := Port.Tape n L R
    (allowance n L R : K) ≤ 770304000*n*(L:K)^6/ε ∧
    (queryLimit n L R : K) ≤ 3081216000*n*(L:K)^6/ε + 10*L+15 ∧
    ∀ I : Input n, Legal I L (banksProgram hn L R I) ∧
      (∀ a : T, (banksRun hn L R a I).1 = ((Port.protocol hn L R a).run I).1 ∧
        ∀ u v, (banksCall hn L R a I u v).2 ≤ queryLimit n L R) ∧
      (univ.filter fun a : T =>
        let y := banksRun hn L R a I
        ¬(y.2 ≤ allowance n L R ∧
          ∃ x G, y.1 = some x ∧ Readable x.code ∧ Spans I.graph G ∧
            (G.card : K) ≤ (1+ε)*n ∧
            (∀ u v, ordinaryAnswer x.code I u v = true ↔ key u v ∈ G) ∧
            (∀ u v, key u v ∈ I.graph → (answer x.code u v = true ↔ key u v ∈ G)))).card *
              n^95 ≤ Fintype.card T := by
  intro L R T
  have h : Limits n L R := limits_for hn ep
  obtain ⟨_,_,_,_,_,pay,all⟩ := spanning hn ep es
  obtain ⟨_,_,_,time,localOk⟩ := local_time hn ep es
  refine ⟨pay,time,fun I => ⟨(banks_program I hn h).preserves (legal_program I hn h),?_,?_⟩⟩
  · intro a
    rw [banksRun_eq hn h,← wordRun_eq hn h]
    exact ⟨((all I).2.1 a).1,fun u v => by
      rw [banks_call hn h]
      exact (localOk I).1 a u v⟩
  · simp only [banksRun_eq hn h,← wordRun_eq hn h]
    exact (all I).2.2

end Spanning.Memory.Register
