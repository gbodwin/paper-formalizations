import Spanning.Decoder

/-! Sparse trie with explicit node addresses. Address zero is initialized
once, and all later allocations write to the next free cell. -/
namespace Spanning.RAM

structure Node where
  bit : Bool
  left : ℕ
  right : ℕ

structure Heap where
  top : ℕ
  cells : ℕ → Node

def nilHeap : Heap := ⟨0,fun _ => ⟨false,0,0⟩⟩

def alloc (H : Heap) (a : Node) : Heap :=
  ⟨H.top+1,Function.update H.cells (H.top+1) a⟩

def Extends (H J : Heap) :=
  H.top ≤ J.top ∧ ∀ i ≤ H.top, J.cells i = H.cells i

theorem Extends.trans {H J K : Heap} (a : Extends H J) (b : Extends J K) :
    Extends H K :=
  ⟨a.1.trans b.1,fun i h => (b.2 i (h.trans a.1)).trans (a.2 i h)⟩

theorem alloc_fresh (H : Heap) (a : Node) : Extends H (alloc H a) := by
  refine ⟨Nat.le_succ _,?_⟩
  intro i h
  exact Function.update_of_ne (by omega : i ≠ H.top+1) _ _

theorem alloc_here (H : Heap) (a : Node) : (alloc H a).cells (alloc H a).top = a :=
  Function.update_self ..

def denotes (H : Heap) (p : ℕ) (t : Bits) : ℕ → Prop
| 0 => p ≤ H.top ∧ (H.cells p).bit = (Bits.read 0 t 0).1
| h+1 => p ≤ H.top ∧ denotes H (H.cells p).left t.left h ∧
    denotes H (H.cells p).right t.right h

theorem nil_ok (h : ℕ) : denotes nilHeap 0 .zero h := by
  induction h with
  | zero => exact ⟨le_rfl,rfl⟩
  | succ h ih => exact ⟨le_rfl,ih,ih⟩

variable {H J : Heap} {p h : ℕ} {t : Bits}

theorem denotes.mono (a : denotes H p t h) (b : Extends H J) : denotes J p t h := by
  induction h generalizing p t with
  | zero =>
    rw [denotes] at a ⊢
    rw [b.2 p a.1]
    exact ⟨a.1.trans b.1,a.2⟩
  | succ h ih =>
    rw [denotes] at a ⊢
    rw [b.2 p a.1]
    exact ⟨a.1.trans b.1,ih a.2.1,ih a.2.2⟩

/-- Read a single field at each internal step, followed by a leaf bit. -/
def lookup (H : Heap) (p x : ℕ) : ℕ → Bool × ℕ
| 0 => ((H.cells p).bit,1)
| h+1 =>
  let child := if x%2 = 0 then (H.cells p).left else (H.cells p).right
  let y := lookup H child (x/2) h
  (y.1,y.2+1)

theorem lookup_ok (a : denotes H p t h) (x : ℕ) :
    lookup H p x h = Bits.read h t x := by
  induction h generalizing p t x with
  | zero =>
    rw [denotes] at a
    rw [lookup,a.2]
    cases t <;> rfl
  | succ h ih =>
    rw [denotes] at a
    by_cases e : x%2 = 0
    · simp only [lookup,Bits.read,e,ite_true,ih a.2.1]
    · simp only [lookup,Bits.read,ite_eq_right e,ih a.2.2]

end Spanning.RAM
