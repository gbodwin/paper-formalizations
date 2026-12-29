import Spanning.Decoder

/-! Dictionary construction from the retained edge list.
Order is immaterial to answers. -/
namespace Spanning.DecoderState
open Finset State

variable {n : ℕ} {G : Graph (Vertex n)} {s : State (Vertex n)}

def replay (n : ℕ) : List (Edge n) → Bits × ℕ
| [] => (.zero,0)
| e::es =>
  let p := replay n es
  let t := Bits.insertAt (height n) p.1 (address e)
  (t.1,p.2+t.2)

theorem replay_spec (es : List (Edge n)) :
    (replay n es).2 = es.length * (height n+1) ∧
    ∀ e, (Bits.read (height n) (replay n es).1 (address e)).1 = true ↔ e ∈ es := by
  induction es with
  | nil => simp [replay,Bits.empty_read]
  | cons e es ih =>
    refine ⟨by simp [replay,Bits.insert_cost,ih.1,Nat.succ_mul],?_⟩
    intro f
    simp only [replay,Bits.read_insert (fits e) (fits f),address_inj.eq_iff,ih.2,List.mem_cons]
    rw [eq_comm (a := e)]

noncomputable def encode (s : State (Vertex n)) : DecoderState n :=
  ⟨(replay n s.saved.toList).1,s.label⟩

theorem encode_ok (s : State (Vertex n)) : Valid (encode s) s := by
  refine ⟨fun e => ?_,fun _ _ => Iff.rfl⟩
  simpa only [encode,Finset.mem_toList] using (replay_spec s.saved.toList).2 e

theorem encoding_cost (b : Built G s) :
    (replay n s.saved.toList).2 ≤ (n-1)*(height n+1) := by
  rw [(replay_spec _).1,Finset.length_toList]
  apply Nat.mul_le_mul_right
  simpa [Vertex] using b.forest_bound

theorem promised_ok (s : State (Vertex n)) (I : Input n) (x y : Vertex n)
    (edge : key x y ∈ I.graph) :
    (((encode s).promised x y).1 = true ↔ key x y ∈ State.output I.graph s) ∧
    ((encode s).promised x y).2 = height n + 3 := by
  obtain ⟨eq,cost⟩ := (encode_ok s).answer x y
  exact ⟨by rw [eq]; exact strong_spec s I x y edge,cost⟩

/-- The label map is the only non-constant-size array, with one entry per
vertex. Repeated lookup touches two entries and the sparse trie. -/
theorem ordinary_ok (s : State (Vertex n)) (I : Input n) (x y : Vertex n) :
    (((encode s).ordinary I x y).1 = true ↔ key x y ∈ State.output I.graph s) ∧
    ((encode s).ordinary I x y).2 = height n + 4 :=
  (encode_ok s).full I x y

def many (x y : Vertex n) : List (DecoderState n) → Bool × ℕ
| [] => (false,0)
| d::ds =>
  let r := d.promised x y
  let t := many x y ds
  (r.1 || t.1,r.2+t.2)

theorem many_spec (ss : List (State (Vertex n))) (x y : Vertex n) :
    many x y (ss.map encode) =
      (ss.any (fun s => s.query (key x y)),ss.length*(height n+3)) := by
  induction ss with
  | nil => simp [many]
  | cons s ss ih =>
    obtain ⟨eq,cost⟩ := (encode_ok s).answer x y
    simp [many,ih,eq,cost,strong,Nat.succ_mul]
    omega

theorem many_ok (G : Graph (Vertex n)) (ss : List (State (Vertex n))) (x y : Vertex n)
    (edge : key x y ∈ G) :
    ((many x y (ss.map encode)).1 = true ↔ key x y ∈ answers G ss) ∧
    (many x y (ss.map encode)).2 = ss.length*(height n+3) := by
  rw [many_spec]
  simp [answers,edge]

end Spanning.DecoderState
