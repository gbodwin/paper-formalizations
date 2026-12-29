import DynamicSpanners.Edits.Account
import DynamicSpanners.PrefixOps

namespace DynamicSpanners.Events
open Finset
variable {V : Type*} [LinearOrder V] [Fintype V]

abbrev Edge (V : Type*) := V × V

def edit (add : Bool) (e : Edge V) (g : Graph V) :=
  if add then insert e g else g.erase e

def flip (g : Graph V) (e : Edge V) := edit (decide (e ∉ g)) e g

def legal (add : Bool) (e : Edge V) (g : Graph V) := if add then e ∉ g else e ∈ g

def stripe (d : ℕ) (e : Edge V) (g : Graph V) : Graph V :=
  ({e.1,e.2} : Finset V).biUnion fun u => (first d (nbr g u)).image (u, ·)

theorem stripe_mem (d : ℕ) (e f : Edge V) (g : Graph V) :
    f ∈ stripe d e g ↔ f.1 ∈ ({e.1,e.2} : Finset V) ∧ f ∈ B d g := by
  rcases f with ⟨u,v⟩
  simp [stripe,B]; grind

theorem stripe_size (d : ℕ) (e : Edge V) (g : Graph V) :
    (stripe d e g).card ≤ 2*d := by
  have a : ({e.1,e.2} : Finset V).card ≤ 2 := (card_insert_le ..).trans (by simp)
  apply le_trans _ (Nat.mul_le_mul_right d a)
  apply unionBound
  intro u _
  exact card_image_le.trans (by rw [first_size]; exact min_le_left ..)

theorem off (d : ℕ) (e f : Edge V) (b : Bool) (g : Graph V)
    (h : f.1 ∉ ({e.1,e.2} : Finset V)) :
    f ∈ B d (edit b e g) ↔ f ∈ B d g := by
  rcases e with ⟨x,y⟩
  rcases f with ⟨u,v⟩
  simp at h
  have a : nbr (edit b (x,y) g) u = nbr g u := by
    ext w
    cases b <;> simp [nbr,edit,h.1,h.2]
  simp [B,a]

theorem stripe_diff (d : ℕ) (e : Edge V) (b : Bool) (g : Graph V) :
    let h := edit b e g
    stripe d e g \ stripe d e h = B d g \ B d h ∧
      stripe d e h \ stripe d e g = B d h \ B d g := by
  dsimp only
  constructor <;> ext f <;> simp only [mem_sdiff,stripe_mem] <;>
    by_cases u : f.1 ∈ ({e.1,e.2} : Finset V)
  all_goals simp [u]
  all_goals simp [off d e f b g u]

/-- Membership uses the selected-neighbor dictionary at just one tail in each group. -/
def held (d : ℕ) (e : Edge V) : List (Graph V) → Bool
  | [] => false
  | g::gs => decide (e.2 ∈ first d (nbr g e.1)) || held d e gs

def screen (d : ℕ) (gs : List (Graph V)) (xs : Graph V) :=
  xs.filter fun e => held d e gs = false

theorem held_ok (d : ℕ) (e : Edge V) (gs : List (Graph V)) :
    held d e gs = true ↔ e ∈ remnant d gs := by
  rcases e with ⟨x,y⟩
  induction gs with
  | nil => simp [held,remnant,combine]
  | cons g gs ih =>
    change _ ↔ (x,y) ∈ B d g ∪ remnant d gs
    simp [held,ih,B]

theorem screen_ok (d : ℕ) (gs : List (Graph V)) (xs : Graph V) :
    screen d gs xs = xs \ remnant d gs := by
  ext e
  simp [screen,← held_ok]

omit [Fintype V] in
theorem overlay (x y z : Graph V) : (x \ y) \ z = (x ∪ z) \ (y ∪ z) := by
  ext e
  simp only [mem_union,mem_sdiff]
  tauto

end DynamicSpanners.Events
