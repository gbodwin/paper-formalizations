import Spanning.StageAssign

namespace Spanning.Stage
open Scan Multi Finset Shuffle GeneralRead
variable {n l r j k : ℕ} {I : Input n} {p : Data n} {m : Mode}

def fill (m : Mode) (l : ℕ) (a : Names n) (es : List (Edge n)) : Memory.CPU.Task (Layer n) :=
  let active := fun v => (a v).isSome
  let c := fun v => (a v).getD v
  let live := es.filter fun e => active e.1 && active e.2
  let q := Prepare.assemble m c live
  ⟨⟨q.val,active,2*l⟩, q.steps+12*es.length+14*n+7⟩

theorem fill_bound {a : Names n} (valid : Covered I.graph (fun v => (a v).getD v))
    {t : OrderTape n} (leg : t ∈ allTapes I) (l k : ℕ) (m : Mode) :
    (fill m l a (Shuffle.ordered I k t)).steps ≤ Prepare.budget n k+12*(n*k)+14*n+7 := by
  let active := fun v => (a v).isSome
  have c := Prepare.assemble_ok I.simple valid m _ (keep_legal I k leg active)
  have len := ordered_size (Fintype.mem_piFinset.mp leg) k
  have s : (keep I k t active).length ≤ n*k := (List.length_filter_le ..).trans len
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (c.2.2.trans
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ s) _) _))
      (Nat.mul_le_mul_left _ len)) _) _

noncomputable def createLayer (I : Input n) (m : Mode) (l r j : ℕ) (p : Data n) :=
  let a := allocate I l j p.1 p.2.1
  let b := Price.collect I (2*r*j) p.2.2 (List.finRange n)
  let q := fill m l a.val b.val
  (⟨q.val,a.steps+b.steps+q.steps+16*n+12⟩ : Memory.CPU.Task (Layer n))

def limit (n k x : ℕ) := Prepare.budget n k+45*(n*k)+70*n+29+33*x

theorem create_ok (leg : p ∈ domain I l) (ok : Pass I m l r j p) :
    let q := createLayer I m l r j (clip I l (2*r*j) p)
    q.val = frame I m l r j p ∧ q.steps ≤ limit n (2*r*j) (cost I l j p.2.1) := by
  have g := mem_product.mp (mem_product.mp leg).2
  have h := allocated leg j (2*r*j)
  have b := gather_clip g.2 (2*r*j)
  have covered : Covered I.graph (fun v => (assign I l j p.1 p.2.1 v).getD v) := by
    rw [assign_eq (mem_product.mp leg).1 g.1 ok.2]
    exact spokeAt I.graph (orders I l p.1) (excluded l j) p.2.1
  have e := fill_bound covered g.2 l (2*r*j) m
  dsimp only [clip,truncate] at h b
  simp only [createLayer,clip,truncate,h.1,b.1,limit]
  exact ⟨rfl,by omega⟩

end Spanning.Stage
