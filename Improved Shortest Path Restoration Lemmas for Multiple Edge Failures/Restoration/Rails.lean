import Restoration.Path
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card

namespace Restoration

/-- An outer chain of protected links together with a finite set of chords.
One unused final link allows total indexing at the terminal vertex. -/
structure Net (C : Type) where
  n : ℕ
  r : ℕ
  left : C → ℕ
  right : C → ℕ
  order : ∀ c, left c < right c
  top : ∀ c, right c ≤ n
  distinct : ∀ c d, left c = left d → right c = right d → c = d

namespace Net
open Finset
noncomputable section
variable {C : Type} (B : Net C)

abbrev Lane := Fin (B.r+1)
abbrev Mid := Fin (B.n+1) × B.Lane
abbrev V := Fin (B.n+2) ⊕ B.Mid
abbrev E := (B.Mid × Bool) ⊕ C

def node (i : ℕ) : B.V := .inl ⟨i % (B.n+2), Nat.mod_lt _ (by omega)⟩
def mid (i : ℕ) (a : B.Lane) : B.Mid := (⟨i % (B.n+1), Nat.mod_lt _ (by omega)⟩, a)
def ht : B.V → ℕ
  | .inl i => 2*i.val
  | .inr m => 2*m.1.val+1

theorem node_ht {i : ℕ} (h : i ≤ B.n+1) : B.ht (B.node i) = 2*i := by
  simp [ht, node, Nat.mod_eq_of_lt (by omega : i < B.n+2)]

def graph : Graph B.V B.E where
  src
    | .inl (m,false) => B.node m.1.val
    | .inl (m,true) => .inr m
    | .inr c => B.node (B.left c)
  dst
    | .inl (m,false) => .inr m
    | .inl (m,true) => B.node (m.1.val+1)
    | .inr c => B.node (B.right c)
  w _ := 1
  nn _ := zero_le_one

theorem rail_rise (m : B.Mid) (b : Bool) :
    B.ht (B.graph.dst (.inl (m,b))) = B.ht (B.graph.src (.inl (m,b)))+1 := by
  have h := m.1.isLt
  cases b
  · change 2*m.1.val+1 = B.ht (B.node m.1.val)+1
    rw [B.node_ht (by omega)]
  · change B.ht (B.node (m.1.val+1)) = 2*m.1.val+1+1
    rw [B.node_ht (by omega)]
    omega

theorem rise (e : B.E) : B.ht (B.graph.src e) < B.ht (B.graph.dst e) := by
  rcases e with ⟨m,b⟩ | c
  · rw [B.rail_rise]; omega
  · have a := B.order c
    have b := B.top c
    change B.ht (B.node (B.left c)) < B.ht (B.node (B.right c))
    rw [B.node_ht (by omega), B.node_ht (by omega)]
    omega

theorem simple (e d : B.E) (eq : Step B.graph e (B.graph.src d) (B.graph.dst d)) :
    e = d := by
  rcases eq with ⟨a,b⟩ | ⟨a,b⟩
  · rcases e with ⟨m,(_|_)⟩ | c <;> rcases d with ⟨t,(_|_)⟩ | z <;>
      simp [graph,node] at a b ⊢
    · exact b.symm
    · exact a.symm
    · have ac := B.order c
      have bc := B.top c
      have az := B.order z
      have bz := B.top z
      simp only [Nat.mod_eq_of_lt (by omega : B.left c < B.n+2),
        Nat.mod_eq_of_lt (by omega : B.right c < B.n+2),
        Nat.mod_eq_of_lt (by omega : B.left z < B.n+2),
        Nat.mod_eq_of_lt (by omega : B.right z < B.n+2)] at a b
      exact B.distinct _ _ a.symm b.symm
  · have h := B.rise d
    rw [a,b] at h
    exact ((B.rise e).not_ge h.le).elim

def atIndex (i : ℕ) : B.V :=
  if i%2 = 0 then B.node (i/2) else .inr (B.mid (i/2) 0)

def rail (i : ℕ) : B.E := .inl (B.mid (i/2) 0, decide (i%2 = 1))

theorem even_at (i : ℕ) : B.atIndex (2*i) = B.node i := by
  simp [atIndex]

theorem index_step (i : ℕ) (hi : i < 2*B.n) :
    Step B.graph (B.rail i) (B.atIndex i) (B.atIndex (i+1)) := by
  left
  have sm := Nat.mod_eq_of_lt (by omega : i/2 < B.n+1)
  by_cases h : i%2 = 0
  · simp only [atIndex, rail, h, show (i+1)%2 = 1 by omega,
      show (i+1)/2 = i/2 by omega, ↓reduceIte, graph, mid, sm]
    simp
  · have ho : i%2 = 1 := by omega
    simp [atIndex, rail, ho, show (i+1)%2 = 0 by omega, show (i+1)/2 = i/2+1 by omega,
      graph, mid, sm]

def outer : Path B.graph where
  n := 2*B.n
  atV := B.atIndex
  coord i := i
  link i := {B.rail i}
  step i hi := ⟨_, rfl, B.index_step i hi, by simp [graph]⟩

variable [DecidableEq C] [Fintype C]

def faults : Finset B.E := univ.image Sum.inr

theorem fault_count : B.faults.card = Fintype.card C := by
  simp [faults, card_image_of_injective _ Sum.inr_injective]

theorem outer_lower {x y : B.V} {d : ℝ} {S : Finset B.E} (w : Walk B.graph x y d S)
    (free : Disjoint S B.faults) :
    (B.ht y : ℝ) ≤ B.ht x + d := by
  induction w with
  | nil => simp
  | @cons e i j k t U h _ ih =>
    obtain ⟨he,hu⟩ := disjoint_insert_left.mp free
    have h1 := ih hu
    rcases e with ⟨m,b⟩ | c
    · have rise : (B.ht (B.graph.dst (.inl (m,b))) : ℝ) =
          B.ht (B.graph.src (.inl (m,b)))+1 := by rw [B.rail_rise]; simp
      have cost : B.graph.w (.inl (m,b)) = 1 := rfl
      rcases h with ⟨a,l⟩ | ⟨a,l⟩ <;> rw [a,cost] <;> rw [l] at h1 <;>
        linarith only [h1,rise]
    · exact (he (mem_image.mpr ⟨c,mem_univ _,rfl⟩)).elim

theorem valid : B.outer.Valid B.faults 0 B.outer.n := by
  constructor
  · intro i _ _
    simp [outer,rail,faults]
  · intro d S w free
    have a := B.outer_lower w free
    change (B.ht (B.atIndex (2*B.n)) : ℝ) ≤ B.ht (B.atIndex 0) + d at a
    rw [B.even_at, B.node_ht (by omega), show B.atIndex 0 = B.node 0 by rfl,
      B.node_ht (by omega)] at a
    simpa [outer,Path.width] using a

end
end Net
end Restoration
