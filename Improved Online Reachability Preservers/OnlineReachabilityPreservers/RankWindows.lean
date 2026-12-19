import OnlineReachabilityPreservers.HalfSixPieceReduction

/-! A limitation of separating both row scores. Divide a long row into
blocks of D positions. Position x in block b gets an arc score at the
start of block b - 4^(1 + x % h), and early-return score x - 1.
We count only the tail where all these earlier blocks exist. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.RankWindows
open Finset
open scoped Classical

abbrev Cell := ℕ × ℕ
def block (D : ℕ) (x : Cell) := x.1 / D
def gap (h : ℕ) (x : Cell) := 4^(x.1 % h + 1)
def start (D h : ℕ) (x : Cell) := block D x - gap h x
def count (s : Finset Cell) (D b : ℕ) := (s.filter fun x => block D x = b).card

structure Packing (s : Finset Cell) (D h B q L : ℕ) : Prop where
  unique : ∀ x ∈ s, ∀ y ∈ s, x.1 = y.1 → x = y
  label : ∀ x ∈ s, x.2 < q
  fit : ∀ x ∈ s, block D x < B
  room : ∀ x ∈ s, gap h x ≤ block D x
  cap : ∀ i, (s.filter fun x => x.2 = i).card ≤ L
  near : ∀ a ∈ s, ∀ b ∈ s, ∀ x ∈ s, ∀ y ∈ s,
    a.2 = b.2 → x.2 = y.2 → a.2 ≠ x.2 → a.1 ≤ x.1 → x.1 < y.1 → y.1 < b.1 → False
  far : ∀ a ∈ s, ∀ b ∈ s, ∀ x ∈ s, ∀ y ∈ s,
    a.2 = b.2 → x.2 = y.2 → a.2 ≠ x.2 → a ≠ b →
    start D h a ≤ block D x → block D y < start D h b → x.1 < y.1 → False

variable {s : Finset Cell} {D h B q L : ℕ} {a b x y : Cell}

theorem thin (P : Packing s D h B q L)
    (ha : a ∈ s) (hb : b ∈ s) (same : a.2 = b.2) (diff : a ≠ b)
    {j : ℕ} (lo : start D h a ≤ j) (hi : j < start D h b) :
    count s D j ≤ L + q := by
  let u := s.filter fun x => block D x = j ∧ x.2 ≠ a.2
  have small : u.card ≤ q := by
    rw [← card_range q]
    apply card_le_card_of_injOn Prod.snd
    · exact fun x hx => mem_range.mpr (P.label x (mem_filter.mp hx).1)
    intro x hx y hy eq
    obtain ⟨sx,jx,nx⟩ := mem_filter.mp hx
    obtain ⟨sy,jy,ny⟩ := mem_filter.mp hy
    rcases lt_trichotomy x.1 y.1 with lt|e|lt
    · exact (P.far a ha b hb x sx y sy same eq nx.symm diff (jx ▸ lo) (jy ▸ hi) lt).elim
    · exact P.unique x sx y sy e
    exact (P.far a ha b hb y sy x sx same eq.symm ny.symm diff (jy ▸ lo) (jx ▸ hi) lt).elim
  have sub : (s.filter fun x => block D x = j) ⊆ (s.filter fun x => x.2 = a.2) ∪ u := by
    intro z hz
    obtain ⟨sz,jz⟩ := mem_filter.mp hz
    by_cases e : z.2 = a.2
    · exact mem_union_left _ (mem_filter.mpr ⟨sz,e⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨sz,jz,e⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add (P.cap _) small))

def Mixed (s : Finset Cell) (D h : ℕ) (x : Cell) :=
  ∃ b ∈ s, x.2 = b.2 ∧ block D x = block D b ∧ gap h b < gap h x

theorem four {u v : ℕ} (lt : 4^u < (4:ℕ)^v) : 4*4^u ≤ 4^v := by
  have uv : u+1 ≤ v := Nat.lt_of_not_ge fun l =>
    lt.not_ge (Nat.pow_le_pow_right (by decide) l)
  simpa [pow_succ,mul_comm] using Nat.pow_le_pow_right (by decide : 0 < (4:ℕ)) uv

theorem no_collision (P : Packing s D h B q L) (ha : a ∈ s)
    (mix : Mixed s D h a) (hx : x ∈ s) (many : L+q < count s D (block D x))
    (eq : start D h a = start D h x) (lt : gap h x < gap h a) : False := by
  obtain ⟨b,hb,same,blockEq,less⟩ := mix
  have one : 4*gap h b ≤ gap h a := four less
  have two : 4*gap h x ≤ gap h a := four lt
  have room := P.room a ha
  have room' := P.room x hx
  unfold start at eq
  exact many.not_ge (thin P ha hb same (by rintro rfl; omega)
    (by unfold start; omega) (by unfold start; omega))

theorem same_slot (P : Packing s D h B q L)
    (ha : a ∈ s) (ma : Mixed s D h a) (ca : L+q < count s D (block D a))
    (hb : b ∈ s) (mb : Mixed s D h b) (cb : L+q < count s D (block D b))
    (eq : start D h a = start D h b) :
    block D a = block D b ∧ gap h a = gap h b := by
  have one : ¬ gap h b < gap h a := no_collision P ha ma hb cb eq
  have two : ¬ gap h a < gap h b := no_collision P hb mb ha ca eq.symm
  have ra := P.room a ha
  have rb := P.room b hb
  unfold start at eq
  omega

end OnlineReachabilityPreservers.RankWindows
