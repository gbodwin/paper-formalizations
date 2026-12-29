import Spanning.TotalClock

namespace Spanning.Total
open Memory Memory.Register Memory.Bounds Random Adjacency Finset
variable {n L R : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [FloorSemiring K] {ε : K}

def Sound (I : Input n) (ε : K) (s : Store n) :=
  Spans I.graph (graph I s) ∧ ((graph I s).card:K) ≤ (1+ε)*n

open Classical in
theorem total_tail (hn : 2 ≤ n) (ep : 0 < ε) (es : ε < 1) :
    let L := Nat.clog 2 n
    let R := State.factor (Sampling.Machine.resolution ε n) L
    let T := Port.Tape n L R
    ∀ (I : Input n) (init : Initial n L) (old : Banks n L),
      (univ.filter fun z : T => ¬Sound I ε (run hn R init old z I).val).card * n^95 ≤
        Fintype.card T := by
  intro L R T I init old
  have h : Limits n L R := limits_for hn ep
  apply le_trans _ ((constructed hn ep es).2.2 I init old)
  apply Nat.mul_le_mul_right
  apply card_le_card
  intro z hz
  obtain ⟨a,b⟩ := mem_filter.mp hz
  refine mem_filter.mpr ⟨a,?_⟩
  dsimp only
  rintro ⟨cost,x,G,eq,_,sp,sz,ans⟩
  apply b
  rw [faithful hn h init old z I cost,eq,Sound,same_graph I x sp.1 ans]
  exact ⟨sp,sz⟩

theorem valid_all (hn : 2 ≤ n) (ep : 0 < ε) (es : ε < 1) :
    let L := Nat.clog 2 n
    let R := State.factor (Sampling.Machine.resolution ε n) L
    ∀ (I : Input n) (init : Initial n L) (old : Banks n L) (z : Port.Tape n L R),
      valid (run hn R init old z I).val := by
  intro L R I init old z x hit
  obtain ⟨h,_,_,_,_,_,_,_,all⟩ := physical_upper hn ep es
  exact ((all I init old).2.1 z).2.2 x (exact_hit hn h init old z I hit)

end Spanning.Total
