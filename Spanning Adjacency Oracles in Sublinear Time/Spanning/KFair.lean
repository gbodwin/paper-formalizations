import Spanning.KRoll

namespace Spanning.CertRead
open Memory Sampling Sampling.Machine Memory.Register Memory.Bounds Finset
variable {n L R f m : ℕ} {A : Type} {I : Input n} {a : Frame n L} {o : Order n}
  {s : State (Vertex n)} {M : Machine n}

def scanPrice (n k : ℕ) := k*(10*Nat.clog 2 n+13)+25

def update (I : Input n) (o : Order n) (a : Frame n L) (e : Option (Edge n))
    (next : Frame n L → Op L A) :=
  let t := commitStage I o a e
  Op.pay t.steps (next t.val)

/-- The only live-pool test is a scan of the L physical mass headers.
After the fresh sampler calls, select scans for the first usable
edge. Pay for checking even the unused suffix at every decoder. -/
def pass (I : Input n) (o : Order n) (ds : List (RAM.Local n)) (L Q j : ℕ)
    (next : RAM.Local n → Op L A) : ℕ → Frame n L → Op L A
| 0, a => .pay 6 (next (packStage o.base a.cells a.heap))
| f+1, a =>
  if a.b < L then
    let u := look a.cells.rows 0
    .pay (u.steps+20) (
      if 0 < u.val.mass then
        let m := State.lengthAt Q j a.b
        collect a o.base I m fun w =>
          .pay (m*scanPrice n ds.length)
            (update I o a (select ds (ready o a) a.b w) (pass I o ds L Q j next f))
      else update I o a none (pass I o ds L Q j next f))
  else .pay 6 (next (packStage o.base a.cells a.heap))

theorem header_test (h : Limits n L R) (z : Built I o a.b f a.cells a.heap M s) :
    let u := look a.cells.rows 0
    u.steps = 7*L+1 ∧ (0 < u.val.mass ↔ (State.pool I.graph s a.b).Nonempty) := by
  let v := Register.view o.base a.cells
  have r : Register.Represents v.index a.cells.rows := decode_rep _ _
  change (look a.cells.rows 0).steps = 7*L+1 ∧ _
  simp only [look_eq (space h) r z.safe.live.rows,(CPU.header_spec ..).1,(CPU.header_spec ..).2,
    true_and]
  change 0 < (Memory.view v).massAt L ↔ _
  rw [same_mass z.model]
  exact z.valid.nonempty h.basic.2.2.1

theorem scan_bill (ds : List (RAM.Local n)) (a : Live (Vertex n)) (b : ℕ)
    (w : Fin m → Edge n) :
    ∑ i, ((keep ds a b (w i)).steps + 8) = m*scanPrice n ds.length := by
  simp only [keep_cost,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,scanPrice]

end Spanning.CertRead
