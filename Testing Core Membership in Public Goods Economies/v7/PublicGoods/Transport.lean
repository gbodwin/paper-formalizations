import PublicGoods.Packets
set_option autoImplicit false
noncomputable section
open Set
namespace PublicGoods.Economy.Transport

/-- Only primal coordinates and the dual matrix, with no index or basis channel. -/
inductive Request : Type → Type 1 where
  | floor {ι : Type} [Fintype ι] [Nonempty ι] (t : Vec ι) : Request (FloorOut t)
  | gain {ι : Type} [Fintype ι] [Nonempty ι] (E : Economy ι) (a t : Vec ι) (ha : a ∈ Box) :
      Request (GainOut E a t)
  | prices {ι : Type} [Fintype ι] [Nonempty ι] (E : Economy ι) (x : Vec ι) (hx : x ∈ Box)
      (hn : ∀ y ∈ Icc 0 x, ¬ ∀ i, E.u x i < E.u y i) :
      Request {p // E.Multiplier x p 0}
  | residual {ι : Type} [Fintype ι] (S : Finset ι) (x : Vec S) (p : Price S) (hx : 0 ≤ x) :
      Request (PackOut S x p)

abbrev Backend := ∀ {X : Type}, Request X → X

def exactBackend : Backend := by
  intro X q
  cases q with
  | floor t => exact solveFloor t
  | gain E a t ha => exact finiteSolver (.gain E a t ha)
  | prices E x hx hn => exact finiteSolver (.dual E x hx hn)
  | residual S x p hx => exact solvePack S x p hx

def Request.words {X : Type} (q : Request X) : ℕ := by
  cases q with
  | floor _ => exact 1
  | @gain ι _ _ _ _ _ _ => exact Fintype.card ι + 1
  | @prices ι _ _ _ _ _ _ => exact (Fintype.card ι)^2
  | @residual ι _ _ _ _ _ => exact Fintype.card ι + 1

/-- A strong dual is recoverable from precisely the matrix of entries used on the wire. -/
theorem prices_encoded {ι : Type} [Fintype ι] {p q : Price ι}
    (he : ∀ i j, p (entry i j) = q (entry i j)) : p = q := by
  ext Y
  rw [entries p,entries q]
  simp only [he]

inductive Program : Type 1 where
  | halt (b : Bool)
  | ask {X : Type} (q : Request X) (k : X → Program)
  | branch (r s : ℝ) (yes : r < s → Program) (no : ¬ r < s → Program)

structure Receipt where
  answer : Bool
  calls : ℕ
  instructions : ℕ
  words : ℕ
  payload : List ℝ

def coords {ι : Type} [Fintype ι] (v : Vec ι) : List ℝ :=
  Finset.univ.toList.map v

def Request.serialize {X : Type} (q : Request X) : X → List ℝ := by
  cases q with
  | floor _ => exact fun z => [z.val]
  | gain _ _ _ _ => exact fun g => g.value :: coords g.x
  | @prices ι _ _ _ _ _ _ =>
    exact fun p => coords (ι := ι × ι) fun ij => p.val (entry ij.1 ij.2)
  | residual _ _ _ _ => exact fun w => w.val.1 :: coords w.val.2

theorem serialize_length {X : Type} (q : Request X) (x : X) :
    (q.serialize x).length = q.words := by
  cases q <;> simp [Request.serialize,Request.words,coords,sq]

def Receipt.charge (r : Receipt) (calls words : ℕ) (packet : List ℝ) : Receipt :=
  ⟨r.answer,r.calls+calls,r.instructions+1,r.words+words,packet ++ r.payload⟩

def Program.run (o : Backend) : Program → Receipt
  | .halt b => ⟨b,0,1,0,[]⟩
  | .ask q k => (run o (k (o q))).charge 1 q.words (q.serialize (o q))
  | .branch r s yes no =>
    (if h : r < s then run o (yes h) else run o (no h)).charge 0 0 []

def Good (P : Prop) (q t w : ℕ) (r : Receipt) :=
  (r.answer = true ↔ P) ∧ r.calls ≤ q ∧ r.instructions ≤ t ∧ r.words ≤ w ∧ r.payload.length = r.words

theorem charge {P : Prop} {q t w : ℕ} {r : Receipt} (h : Good P q t w r) (a b : ℕ) (packet : List ℝ) (hl : packet.length = b) :
    Good P (q+a) (t+1) (w+b) (r.charge a b packet) :=
  ⟨h.1,Nat.add_le_add_right h.2.1 _,Nat.add_le_add_right h.2.2.1 _,
    Nat.add_le_add_right h.2.2.2.1 _,by simp [Receipt.charge,h.2.2.2.2,hl,Nat.add_comm]⟩

structure Plan (P : Prop) (q t w : ℕ) where
  code : Program
  valid : ∀ o : Backend, Good P q t w (code.run o)

namespace Plan
variable {P : Prop} {q t w q' t' w' : ℕ}

def relax (p : Plan P q t w) (hq : q ≤ q') (ht : t ≤ t') (hw : w ≤ w') : Plan P q' t' w' :=
  ⟨p.code,fun o => by
    obtain ⟨a,b,c,d,e⟩ := p.valid o
    exact ⟨a,b.trans hq,c.trans ht,d.trans hw,e⟩⟩

def yes (h : P) : Plan P 0 1 0 :=
  ⟨.halt true,fun _ => ⟨iff_of_true rfl h,le_rfl,le_rfl,le_rfl,rfl⟩⟩

def no (h : ¬ P) : Plan P 0 1 0 :=
  ⟨.halt false,fun _ => ⟨iff_of_false (show ¬ false = true by decide) h,
    le_rfl,le_rfl,le_rfl,rfl⟩⟩

def ask {X : Type} (a : Request X) (k : X → Plan P q t w) :
    Plan P (q+1) (t+1) (w+a.words) :=
  ⟨.ask a (fun x => (k x).code),fun o => charge ((k (o a)).valid o) 1 _ _ (serialize_length a (o a))⟩

def test (r s : ℝ) (left : r < s → Plan P q t w) (right : ¬ r < s → Plan P q t w) :
    Plan P q (t+1) w := by
  refine ⟨.branch r s (fun h => (left h).code) (fun h => (right h).code),fun o => ?_⟩
  rw [Program.run]
  split
  · exact charge ((left ‹_›).valid o) 0 0 [] rfl
  exact charge ((right ‹_›).valid o) 0 0 [] rfl
end Plan

/-- Each round with j active indices sends j+1, j², n+1 output words at most. -/
def traffic (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => traffic n k + (n+1) + (k+1)^2 + (k+1+1)

theorem traffic_exact (n k : ℕ) :
    3 * traffic n k = k * ((k+1)*(k+2) + 3*(n+2)) := by
  induction k with
  | zero => simp [traffic]
  | succ k ih =>
    rw [traffic,mul_add,mul_add,mul_add,ih]
    ring

end PublicGoods.Economy.Transport

