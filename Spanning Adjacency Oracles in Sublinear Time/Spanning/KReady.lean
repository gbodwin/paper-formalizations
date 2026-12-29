import Spanning.KRead
import Spanning.SingleLemma

namespace Spanning.CertRead
open Memory Sampling Sampling.Machine State Finset Memory.Register Memory.Bounds
variable {n L R b f : ℕ} {ds : List (RAM.Local n)} {ss : List (State (Vertex n))}
  {I : Input n} {C : Cells n L} {M : Machine n} {s : State (Vertex n)}
  {o : Order n} {H : RAM.Heap}

structure Built (I : Input n) (o : Order n) (b f : ℕ) (C : Cells n L)
    (H : RAM.Heap) (M : Machine n) (s : State (Vertex n)) : Prop extends
    Single.Ready I o b f C H M s where
  trie : RAM.denotes H H.top M.bits (height n)

theorem init_built (h : Limits n L R) (I : Input n) (o : Order n) :
    Built I o 0 (n+L) (refillCells L (blank o.base) I.degree o 0)
      RAM.nilHeap (Machine.init I o) State.start :=
  ⟨Single.first_ready h I o,RAM.nil_ok _⟩

theorem Built.next (z : Built I o b (f+1) C H M s) (h : Limits n L R)
    (stage : b < L) {e : Edge n} (ok : e ∈ State.successes I.graph s b) :
    let t := changeCells C I.degree o b H (some e)
    Built I o b f t.val.1 t.val.2 (M.step I b e).1 (s.merge e) := by
  refine ⟨z.toReady.next h stage ok,?_⟩
  have t : (changeCells C I.degree o b H (some e)).val.2 = RAM.update H (some e) := by
    simp only [changeCells,path_eq h z.safe e,(CPU.install_spec H e).1]
  rw [t]
  exact RAM.update_ok z.trie I o b (some e)

theorem Built.advance (z : Built I o b (f+1) C H M s) (h : Limits n L R)
    (stage : b < L) :
    Built I o (b+1) f (refillCells L (Register.view o.base C) I.degree o (b+1))
      H (M.reindex I o b) s :=
  ⟨z.toReady.advance h stage,z.trie⟩

def packStage (base : Vertex n) (C : Cells n L) (H : RAM.Heap) : RAM.Local n :=
  ⟨H,(Register.view base C).names⟩

theorem Built.attach (z : Built I o b f C H M s) (h : Limits n L R)
    (old : Linked n ds ss) : Linked n (packStage o.base C H :: ds) (s :: ss) := by
  have eq : packStage o.base C H = RAM.Local.mk H M.store.names := by rw [packStage,z.model.1]
  rw [eq]
  apply Linked.cons _ _ old
  · apply RAM.readable_of_addressable h.nLarge (x := ⟨⟨H,M.store.names⟩,0,0⟩)
    refine ⟨?_,M.bits,z.trie⟩
    have t := (Nat.le_add_right ..).trans z.safe.nodes
    rw [h.lg] at t
    exact t
  · intro u v
    rw [RAM.answer_eq,RAM.promised_eq z.trie]
    exact (z.valid.decode.answer u v).1

end Spanning.CertRead
