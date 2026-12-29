import Spanning.Trie
import Spanning.Labels

namespace Spanning
open Finset
variable {n : ℕ}
abbrev Edge (n : ℕ) := Vertex n × Vertex n

def address (e : Edge n) := e.1.val + n * e.2.val

theorem address_inj : Function.Injective (address (n := n)) := by
  intro e f h
  have a := congrArg (fun x => x % n) h
  simp only [address,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt e.1.isLt,
    Nat.mod_eq_of_lt f.1.isLt] at a
  unfold address at h
  rw [a] at h
  have b := Nat.eq_of_mul_eq_mul_left (lt_of_le_of_lt (Nat.zero_le _) e.1.isLt)
    (Nat.add_left_cancel h)
  exact Prod.ext (Fin.ext a) (Fin.ext b)

def height (n : ℕ) := Nat.clog 2 n + Nat.clog 2 n

theorem fits (e : Edge n) : address e < 2^height n := by
  have a : n ≤ 2^(Nat.clog 2 n) := Nat.le_pow_clog (by decide) n
  rw [height,pow_add]
  apply lt_of_lt_of_le _ (Nat.mul_le_mul a a)
  calc
    address e < n*(e.2.val+1) := by unfold address; rw [Nat.mul_succ]; have := e.1.isLt; omega
    _ ≤ n*n := Nat.mul_le_mul_left _ e.2.isLt

structure DecoderState (n : ℕ) where
  dict : Bits
  names : Vertex n → Vertex n

namespace DecoderState

def Valid (d : DecoderState n) (s : State (Vertex n)) :=
  (∀ e, (Bits.read (height n) d.dict (address e)).1 = true ↔ e ∈ s.saved) ∧
  (∀ x y, d.names x = d.names y ↔ s.label x = s.label y)

def empty (n : ℕ) : DecoderState n := ⟨.zero,id⟩

theorem empty_ok (n : ℕ) : Valid (empty n) State.start := by
  simp [Valid,empty,State.start,Bits.empty_read]

variable {d : DecoderState n} {s : State (Vertex n)}

/-- Apply the indicated name changes and insert exactly one edge. -/
def extend (d : DecoderState n) (e : Edge n) (names : Vertex n → Vertex n) :
    DecoderState n × ℕ :=
  let t := Bits.insertAt (height n) d.dict (address e)
  (⟨t.1,names⟩,t.2)

theorem Valid.extend_ok (v : Valid d s) (e : Edge n) (names : Vertex n → Vertex n)
    (rep : ∀ x y, names x = names y ↔ (s.merge e).label x = (s.merge e).label y) :
    Valid (d.extend e names).1 (s.merge e) ∧ (d.extend e names).2 = height n + 1 := by
  refine ⟨⟨?_,rep⟩,Bits.insert_cost _ _ _⟩
  intro f
  simp only [extend,Bits.read_insert (fits e) (fits f),address_inj.eq_iff,v.1,State.merge,mem_insert]
  rw [eq_comm (a := e)]

def promised (d : DecoderState n) (u v : Vertex n) : Bool × ℕ :=
  let e := key u v
  let t := Bits.read (height n) d.dict (address e)
  (t.1 || decide (d.names e.1 ≠ d.names e.2),t.2+2)

def ordinary (d : DecoderState n) (I : Input n) (u v : Vertex n) : Bool × ℕ :=
  let t := d.promised u v
  (I.adj u v && t.1,t.2+1)

theorem Valid.answer (v : Valid d s) (u w : Vertex n) :
    (d.promised u w).1 = strong s u w ∧ (d.promised u w).2 = height n + 3 := by
  constructor
  · apply Bool.eq_iff_iff.mpr
    simp [promised,strong,State.query,v.1,v.2]
  · simp [promised,Bits.read_cost]

theorem Valid.full (v : Valid d s) (I : Input n) (u w : Vertex n) :
    ((d.ordinary I u w).1 = true ↔ key u w ∈ State.output I.graph s) ∧
    (d.ordinary I u w).2 = height n + 4 := by
  obtain ⟨eq,cost⟩ := v.answer u w
  exact ⟨by simpa [weak,ordinary,eq] using weak_spec s I u w,by simp [ordinary,cost]⟩

end DecoderState
end Spanning
