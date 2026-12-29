import Spanning.Primitive
import Spanning.FactorLaw
import Spanning.SlotLaw

namespace Spanning.Random
open Finset Sampling Sampling.Machine
variable {A : Type} {n b L i : ℕ} {I : Input n} {M : Machine n}
    {s : State (Vertex n)}

def row (I : Input n) (M : Machine n) (b i : ℕ) (next : Edge n → Code A)
    (again restart : Code A) :=
  let p := M.store.index i
  pick p.count fun z =>
    let x := p.slot z
    pick (2^(i+1)) fun t =>
      if t < I.degree x then
        pick (I.degree x) fun k =>
          let e := readEdge I x k
          orient M b e (next e) restart
      else again

theorem eval_entry (v : Machine.Valid M I s b)
    {x : Vertex n} (hx : x ∈ vertices s b) (dp : 0 < I.degree x)
    (loss : Option A → ℚ) (next : Edge n → Code A) (restart : Code A) :
    Program.ideal loss (pick (I.degree x) fun k =>
        let e := readEdge I x k
        orient M b e (next e) restart) =
    mean (I.degree x) (fun k =>
        let e := readEdge I x k
        Lottery.mix (Program.ideal loss (next e)) (Program.ideal loss restart)
          (1/(copies s b e : ℚ))) := by
  rw [eval_pick loss dp]
  apply mean_congr
  intro k lt
  exact orient_eq v loss (mem_filter.mp (incident_mem I hx lt)).1 _ _

theorem eval_row (v : Machine.Valid M I s b) (large : n ≤ 2^L)
    (live : (State.pool I.graph s b).Nonempty)
    (hi : i ∈ indices (vertices s b) I.degree)
    (loss : Option A → ℚ) (next : Edge n → Code A) (again restart : Code A) :
    let lot := actual v.data.group large live
    Program.ideal loss (row I M b i next again restart) =
      Lottery.mix (∑ e ∈ lot.edges, lot.propose i e *
        Lottery.mix (Program.ideal loss (next e)) (Program.ideal loss restart) (lot.keep e))
        (Program.ideal loss again) (lot.accept i) := by
  intro lot
  let p := M.store.index i
  let B := 2^(i+1)
  let f := fun e => Lottery.mix (Program.ideal loss (next e))
    (Program.ideal loss restart) (1/(copies s b e : ℚ))
  let g := fun x => mean (I.degree x) (fun k => f (readEdge I x k))
  let ok := v.data.group i
  have pos : 0 < p.count := by
    unfold p
    rw [ok.size]
    exact card_pos.mpr (band_of_index hi).live
  have bp : 0 < B := Nat.two_pow_pos _
  unfold row
  dsimp only
  rw [eval_pick loss pos]
  have h := slot_mean ok pos bp g (Program.ideal loss again)
  apply Eq.trans _ (Eq.trans h ?_)
  · apply mean_congr
    intro z hz
    have a := mem_group.mp (ok.read _ hz).1
    have d : 0 < I.degree (p.slot z) := Nat.pos_of_ne_zero a.2.1
    rw [eval_pick loss bp]
    apply mean_congr
    intro t _
    split
    · exact eval_entry v a.1 d loss next restart
    · rfl
  · dsimp only [g]
    rw [weighted_row v.data.group large live hi f]
    rfl

end Spanning.Random
