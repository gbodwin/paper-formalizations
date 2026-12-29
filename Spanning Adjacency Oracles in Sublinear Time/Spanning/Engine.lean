import Spanning.Store
import Spanning.Compiled
import Spanning.Bounded

namespace Spanning.Sampling
open Finset State
variable {n : ℕ}

structure Machine (n : ℕ) where
  store : Store (Vertex n)
  bits : Bits

namespace Machine
variable {I : Input n} {b L : ℕ} {G : Graph (Vertex n)} {e : Edge n}
  {s : State (Vertex n)} {m : Machine n}

def oracle (m : Machine n) : DecoderState n := ⟨m.bits,m.store.names⟩

structure Valid (m : Machine n) (I : Input n) (s : State (Vertex n)) (b : ℕ) : Prop where
  data : m.store.Realizes s I.degree b
  decode : m.oracle.Valid s

structure Order (n : ℕ) where
  base : Vertex n
  listed : List (Vertex n)
  all : listed.toFinset = univ
  unique : listed.Nodup

def init (I : Input n) (o : Order n) : Machine n :=
  ⟨Store.fresh o.base o.listed id single I.degree 0,.zero⟩

theorem initial_ok (I : Input n) (o : Order n) :
    Valid (init I o) I start 0 :=
  ⟨Store.begin_ok _ _ o.all o.unique _,DecoderState.empty_ok _⟩

def reindex (m : Machine n) (I : Input n) (o : Order n) (b : ℕ) : Machine n :=
  ⟨Store.fresh o.base o.listed m.store.names m.store.table I.degree (b+1),m.bits⟩

theorem Valid.rebuild (v : Valid m I s b) (o : Order n) :
    Valid (m.reindex I o b) I s (b+1) :=
  ⟨v.data.reindex _ _ o.all o.unique,v.decode⟩

def step (m : Machine n) (I : Input n) (b : ℕ) (e : Edge n) : Machine n × ℕ :=
  let a := m.store.update I.degree b e
  let z := Bits.insertAt (height n) m.bits (address e)
  (⟨a.1,z.1⟩,a.2+z.2)

theorem Valid.step_ok (v : Valid m I s b) (he : e ∈ successes G s b) :
    Valid (m.step I b e).1 I (s.merge e) b ∧
      (m.step I b e).2 ≤ 4*(leaving s b e).card + (height n + 1) := by
  obtain ⟨d,c⟩ := v.data.next he
  have names : ∀ x y, (m.store.update I.degree b e).1.names x =
      (m.store.update I.degree b e).1.names y ↔
      (s.merge e).label x = (s.merge e).label y := by
    obtain ⟨_,rep,eq,_,_⟩ := d
    rw [← eq]
    exact fun x y => (rep.labels x y).symm
  refine ⟨⟨d,(v.decode.extend_ok e _ names).1⟩,?_⟩
  exact Nat.add_le_add c (Bits.insert_cost _ _ _).le

theorem Valid.queries (v : Valid m I s b) (x y : Vertex n) :
    ((m.oracle.ordinary I x y).1 = true ↔ key x y ∈ output I.graph s) ∧
    (m.oracle.ordinary I x y).2 = height n + 4 :=
  v.decode.full _ _ _

theorem Valid.propose (v : Valid m I s b) (large : n ≤ 2^L)
    (live : (pool I.graph s b).Nonempty) (k : ℕ) :
    let E := pool I.graph s b
    let a := m.store.index
    let f := attempt I s b L a
    let p := ∑ e ∈ E, f e
    let z := rapid I s b L a k
    let c := fun e => 1/(copies s b e : ℚ)
    (∀ e ∈ E, f e / p = 1/(E.card : ℚ)) ∧
    (1 - finished (keepMass E z c) (keepMass E z (fun e => 1-c e)) k) * 2^k ≤ 3 :=
  ⟨(uniform_return v.data.group large live).2,sampler_tail v.data.group large live k⟩

end Machine
end Spanning.Sampling
