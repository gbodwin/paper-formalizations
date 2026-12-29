import Spanning.ClientTotal
import Spanning.ProtocolState

namespace Spanning.Total
open Random Memory Register Adjacency Finset
variable {n L R : ℕ} {I : Input n} {ε : ℝ}

def guarded (n : ℕ) : Reader n (Store n) :=
  withMatrix fun s u v =>
    match s with
    | none => ⟨true,2⟩
    | some x =>
      let q := (readSSS n).promised x.code u v
      ⟨q.val,1+q.steps⟩

def robust (I : Input n) : Store n → Graph (Vertex n)
| none => I.graph
| some x => graph I (some x)

theorem guarded_answers (I : Input n) (s : Store n) :
    Answers (guarded n) s I (robust I s) := by
  cases s with
  | none =>
    refine ⟨?_,?_⟩
    · intro u v
      simp [guarded,withMatrix,robust,Input.adj]
    · intro u v e
      exact iff_of_true rfl e
  | some x => exact (consistent I (some x)).2

theorem guarded_fast (n : ℕ) (s : Store n) : Fast (guarded n) s 12 1 := by
  intro u v
  have c := CPU.lookup_eq n
  unfold CPU.lookupCost height at c
  cases s <;> simp only [guarded,withMatrix,readSSS,time,pow_one,height] <;>
    constructor <;> omega

theorem represented_spans {x : Random.Result n} (rep : represents I x) :
    Spans I.graph (robust I (some x)) := by
  obtain ⟨s,built,h⟩ := rep
  have eq : graph I (some x) = State.output I.graph s := by
    ext e
    rw [graph,mem_filter,State.output,mem_filter]
    apply and_congr_right
    intro g
    change RAM.answer x.code e.1 e.2 = true ↔ s.query e = true
    rw [h,strong,canonical I.simple g]
  rw [robust,eq]
  exact State.lemma_2_4 built

theorem robust_run (hn : 2 ≤ n) (ep : 0 < ε) (es : ε < 1) :
    let L := Nat.clog 2 n
    let R := State.factor (Sampling.Machine.resolution ε n) L
    ∀ (I : Input n) (init : Initial n L) (old : Banks n L) (z : Port.Tape n L R),
      Spans I.graph (robust I (run hn R init old z I).val) := by
  intro L R I init old z
  cases hit : (run hn R init old z I).val with
  | none => exact ⟨Subset.rfl,fun _ _ => Iff.rfl⟩
  | some x =>
    obtain ⟨lim,_,_,_,_,_,_,_,all⟩ := physical_upper hn ep es
    apply represented_spans
    apply protocol_represents hn L R (Nat.le_pow_clog (by decide) _) z
    rw [← ((all I init old).2.1 z).1]
    exact exact_hit hn lim init old z I hit

open Classical in
theorem robust_size (hn : 2 ≤ n) (ep : 0 < ε) (es : ε < 1) :
    let L := Nat.clog 2 n
    let R := State.factor (Sampling.Machine.resolution ε n) L
    let T := Port.Tape n L R
    ∀ (I : Input n) (init : Initial n L) (old : Banks n L),
      (univ.filter fun z : T =>
        (1+ε)*n < ((robust I (run hn R init old z I).val).card:ℝ)).card*n^95 ≤
        Fintype.card T := by
  intro L R T I init old
  have h : Bounds.Limits n L R := Bounds.limits_for hn ep
  apply le_trans _ ((constructed hn ep es).2.2 I init old)
  apply Nat.mul_le_mul_right
  apply card_le_card
  intro z hz
  obtain ⟨a,b⟩ := mem_filter.mp hz
  refine mem_filter.mpr ⟨a,?_⟩
  dsimp only
  rintro ⟨cost,x,G,eq,_,sp,sz,ans⟩
  rw [faithful hn h init old z I cost,eq,robust,same_graph I x sp.1 ans] at b
  exact (not_lt_of_ge sz) b

end Spanning.Total
