import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Directed arc sets encode walks. Undirected graphs have both orientations.
The length predicate includes walks with repeated vertices. -/
namespace Better
variable {V : Type*}
abbrev Arcs (V : Type*) := Finset (V × V)

structure Walk (H : Arcs V) (x y : V) (n : ℕ) where
  atV : ℕ → V
  first : atV 0 = x
  last : atV n = y
  step : ∀ i, i < n → (atV i, atV (i+1)) ∈ H

variable {G H K : Arcs V} {x y z : V} {a b n : ℕ}

def Symm (G : Arcs V) := ∀ ⦃x y⦄, (x,y) ∈ G → (y,x) ∈ G

def Short (G : Arcs V) (x y : V) (n : ℕ) : Prop :=
  ∀ ⦃m⦄, Walk G x y m → n ≤ m

namespace Walk
def mono (w : Walk H x y n) (h : H ⊆ K) : Walk K x y n :=
  ⟨w.atV,w.first,w.last,fun i hi => h (w.step i hi)⟩

def one (h : (x,y) ∈ H) : Walk H x y 1 :=
  ⟨fun i => if i = 0 then x else y, rfl, ite_eq_right (by decide), by
    intro i hi
    obtain rfl : i = 0 := by omega
    exact h⟩

def join (w : Walk H x y a) (v : Walk H y z b) : Walk H x z (a+b) where
  atV i := if i < a then w.atV i else v.atV (i-a)
  first := by
    split
    · exact w.first
    · have ha : a = 0 := by omega
      rw [Nat.zero_sub, v.first, (congrArg w.atV ha).symm.trans w.last |>.symm, w.first]
  last := by simp [v.last]
  step := by
    intro i hi
    by_cases hl : i+1 < a
    · rw [ite_eq_left hl, ite_eq_left (show i < a by omega)]
      exact w.step i (by omega)
    by_cases he : i < a
    · have eq : i+1 = a := by omega
      rw [ite_eq_left he, ite_eq_right hl, show i+1-a=0 by omega, v.first.trans ((congrArg w.atV eq).trans w.last).symm]
      exact w.step i he
    rw [ite_eq_right he, ite_eq_right hl, show i+1-a = i-a+1 by omega]
    exact v.step _ (by omega)

def portion (w : Walk H x y n) (i j : ℕ) (h : i ≤ j) (hj : j ≤ n) :
    Walk H (w.atV i) (w.atV j) (j-i) where
  atV k := w.atV (i+k)
  first := rfl
  last := by rw [Nat.add_sub_of_le h]
  step k hk := w.step _ (by omega)

def pre (w : Walk H x y n) (i : ℕ) (h : i ≤ n) : Walk H x (w.atV i) i :=
  ⟨w.atV,w.first,rfl,fun j hj => w.step _ (by omega)⟩

def post (w : Walk H x y n) (i : ℕ) (h : i ≤ n) : Walk H (w.atV i) y (n-i) where
  atV k := w.atV (i+k)
  first := rfl
  last := by rw [Nat.add_sub_of_le h, w.last]
  step k hk := w.step _ (by omega)

def rev (w : Walk H x y n) (hs : Symm H) : Walk H y x n where
  atV i := w.atV (n-i)
  first := w.last
  last := by rw [Nat.sub_self, w.first]
  step := by
    intro i hi
    rw [show n-i = n-(i+1)+1 by omega]
    exact hs (w.step _ (by omega))

theorem gap (w : Walk H x y n) (le : H ⊆ G) (sh : Short G x y n)
    {i j m : ℕ} (hi : i ≤ n) (hj : j ≤ n) (v : Walk G (w.atV i) (w.atV j) m) :
    j ≤ i + m := by
  have h := sh ((((w.pre i hi).mono le).join v).join ((w.post j hj).mono le))
  omega

theorem prefixShort (w : Walk H x y n) (le : H ⊆ G) (sh : Short G x y n)
    {i : ℕ} (hi : i ≤ n) : Short G x (w.atV i) i := by
  intro m v
  have h := sh (v.join ((w.post i hi).mono le))
  omega

theorem inj (w : Walk H x y n) (le : H ⊆ G) (sh : Short G x y n)
    {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (e : w.atV i = w.atV j) : i = j := by
  have h := w.prefixShort le sh hi
  rw [e] at h
  have a := h ((w.pre j hj).mono le)
  have k := w.prefixShort le sh hj
  rw [← e] at k
  exact le_antisymm a (k ((w.pre i hi).mono le))
end Walk

def Reach (G : Arcs V) (x y : V) := ∃ n, Nonempty (Walk G x y n)

def Preserves (G H P : Arcs V) :=
  ∀ p ∈ P, Reach G p.1 p.2 → ∃ n, Short G p.1 p.2 n ∧ Nonempty (Walk H p.1 p.2 n)

theorem exists_short (h : Reach G x y) : ∃ n, Short G x y n ∧ Nonempty (Walk G x y n) := by
  classical
  exact ⟨Nat.find h, fun _ w => Nat.find_min' h ⟨w⟩, Nat.find_spec h⟩

theorem preserves_iff (h : H ⊆ G) (P : Arcs V) : Preserves G H P ↔
    ∀ p ∈ P, ∀ n, (∃ m ≤ n, Nonempty (Walk G p.1 p.2 m)) ↔
                   (∃ m ≤ n, Nonempty (Walk H p.1 p.2 m)) := by
  constructor
  · intro hp p hmem n
    constructor
    · rintro ⟨m,hm,⟨w⟩⟩
      obtain ⟨k,hk,v⟩ := hp p hmem ⟨m,⟨w⟩⟩
      exact ⟨k,le_trans (hk w) hm,v⟩
    · rintro ⟨m,hm,⟨w⟩⟩
      exact ⟨m,hm,⟨w.mono h⟩⟩
  · intro hp p hmem hr
    obtain ⟨k,hk,v⟩ := exists_short hr
    obtain ⟨m,hm,w⟩ := (hp p hmem k).mp ⟨k,le_rfl,v⟩
    exact ⟨m,fun _ u => le_trans hm (hk u),w⟩

end Better
