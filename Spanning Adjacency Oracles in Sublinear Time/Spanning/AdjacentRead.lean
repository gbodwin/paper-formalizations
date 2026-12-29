import Spanning.Adjacency

namespace Spanning.Adjacency
open Memory Memory.Register Random Finset
variable {n : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [FloorSemiring K] {ε : K}

def readSSS (n : ℕ) : Reader n (RAM.Local n) :=
  withMatrix fun d u v => ⟨RAM.answer d u v,
    RAM.setup.length + (RAM.route (height n)).length + 1⟩

theorem fast_sss : Polylog readSSS (fun _ d => RAM.Readable d) := by
  refine ⟨11,1,fun n d safe u v => ?_⟩
  simp only [readSSS,withMatrix,safe.2.1,time,pow_one]
  unfold height
  constructor
  · omega
  · intro _
    omega

open Classical in
theorem constructed (hn : 2 ≤ n) (ep : 0 < ε) (es : ε < 1) :
    let L := Nat.clog 2 n
    let R := State.factor (Sampling.Machine.resolution ε n) L
    let T := Port.Tape n L R
    Polylog readSSS (fun _ d => RAM.Readable d) ∧
    (CPU.allowance n L R : K) ≤ 770304000*n*(L:K)^6/ε ∧
    ∀ (I : Input n) (init : Initial n L) (old : Banks n L),
      (univ.filter fun a : T =>
        let y := physicalRun hn R init old a I
        ¬(y.2 ≤ CPU.allowance n L R ∧
          ∃ x G, y.1 = some x ∧ RAM.Readable x.code ∧ Spans I.graph G ∧
            (G.card : K) ≤ (1+ε)*n ∧ Answers (readSSS n) x.code I G)).card *
              n^95 ≤ Fintype.card T := by
  intro L R T
  obtain ⟨_,_,_,_,_,t,_,_,all⟩ := physical_upper hn ep es
  exact ⟨fast_sss,t,fun I init old => (all I init old).2.2⟩

end Spanning.Adjacency
