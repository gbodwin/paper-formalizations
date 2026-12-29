import PartialEFT.Main
import Mathlib.Data.Fintype.Sum

namespace PartialEFT
open Finset Graph
open scoped ENNReal
variable {L R E : Type}

/-- Each edge identifies a unique point-line incidence. -/
structure Incidence (L R E : Type) where
  point : E → L
  line : E → R
  unique : ∀ e d, point e = point d → line e = line d → e = d

namespace Incidence
variable (I : Incidence L R E) {a b : ℕ}

def graph : Graph (L ⊕ R) E where
  left e := .inl (I.point e)
  right e := .inr (I.line e)
  loopless e := by simp
  simple e d h := by
    simp only [Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,and_self,or_false] at h
    exact I.unique e d h.1 h.2

def side : L ⊕ R → ℕ
  | .inl _ => 0
  | .inr _ => 1

theorem parity {s t p} (w : I.graph.Walk s t p) :
    (side s + p.length) % 2 = side t := by
  induction w with
  | nil s => cases s <;> simp [side]
  | cons l _ ih =>
    rcases l with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp only [graph,side,List.length_cons] at ih ⊢ <;> omega

/-- A circular alternating sequence of j distinct points and j distinct lines,
cut at one incidence. Simplicity applies to both sorts of vertices. -/
def Polygon (j : ℕ) : Prop :=
  ∃ e p, I.graph.Walk (I.graph.left e) (I.graph.right e) p ∧
    I.graph.Simple (I.graph.left e) (I.graph.right e) p ∧ e ∉ p ∧ p.length+1 = 2*j

def Girth16 : Prop :=
  ∀ e p, I.graph.Walk (I.graph.left e) (I.graph.right e) p → e ∉ p → 14 < p.length

theorem corollaryB3_girth (h : ∀ j, 2 ≤ j → j ≤ 7 → ¬I.Polygon j) : I.Girth16 := by
  intro e p w ne
  obtain ⟨q,i,s,sub⟩ := w.reduce
  have odd := I.parity i
  simp only [graph,side,zero_add] at odd
  have n : e ∉ q := fun m => ne (sub.subset m)
  have one : q.length ≠ 1 := by
    intro he
    obtain ⟨d,rfl⟩ := List.length_eq_one_iff.mp he
    cases i with
    | cons l j =>
      cases j
      have z : I.graph.Link e (I.graph.left e) (I.graph.right e) := Or.inl ⟨rfl,rfl⟩
      exact n (by simp [z.unique l])
  have := sub.length_le
  by_contra! len
  exact h ((q.length+1)/2) (by omega) (by omega) ⟨e,q,i,s,n,by omega⟩

abbrev Copy (E : Type) (a b : ℕ) := E × Fin a × Fin b

def lift (a b : ℕ) : Incidence (L × Fin a) (R × Fin b) (Copy E a b) where
  point z := (I.point z.1,z.2.1)
  line z := (I.line z.1,z.2.2)
  unique := by
    rintro ⟨e,x,y⟩ ⟨d,u,v⟩ i j
    simp only [Prod.mk.injEq] at i j ⊢
    exact ⟨I.unique e d i.1 j.1,i.2,j.2⟩

def collapse : (L × Fin a) ⊕ (R × Fin b) → L ⊕ R := Sum.map Prod.fst Prod.fst

theorem project {p s t} (h : (I.lift a b).graph.Walk s t p) :
    I.graph.Walk (collapse s) (collapse t) (p.map Prod.fst) := by
  induction h with
  | nil => exact .nil _
  | cons l _ ih =>
    apply Walk.cons _ ih
    rcases l with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩

variable [LinearOrder (Copy E a b)]

def siblings (z : Copy E a b) : Finset (Copy E a b) :=
  (univ.image (fun i : Fin a × Fin b => (z.1,i))).erase z

theorem sibling_size (z : Copy E a b) : (siblings z).card ≤ a*b-1 := by
  unfold siblings
  rw [card_erase_of_mem (mem_image.mpr ⟨z.2,mem_univ _,rfl⟩)]
  exact Nat.sub_le_sub_right (by simpa using
    (card_image_le (s := (univ : Finset (Fin a × Fin b))) (f := fun i => (z.1,i)))) _

theorem lemmaB4 (girth : I.Girth16) (z : Copy E a b) {p}
    (w : (I.lift a b).graph.Walk ((I.lift a b).graph.left z) ((I.lift a b).graph.right z) p)
    (nz : z ∉ p) (nf : ∀ d ∈ p, d ∉ siblings z) : 14 < p.length := by
  have no : z.1 ∉ p.map Prod.fst := by
    intro m
    obtain ⟨d,hd,eq⟩ := List.mem_map.mp m
    apply nf d hd
    refine mem_erase.mpr ⟨fun e => nz (e ▸ hd),mem_image.mpr ⟨d.2,mem_univ _,?_⟩⟩
    simp [← eq]
  simpa using girth z.1 _ (I.project w) no

variable [Fintype E]

theorem forced (girth : I.Girth16) {f r : ℕ} (budget : a*b-1 ≤ f) (stretch : r ≤ 14)
    (H : Finset (Copy E a b))
    (eft : (I.lift a b).graph.EFT (fun _ => 1) univ H f r) : H = univ := by
  apply eq_univ_of_forall
  intro z
  by_contra hz
  let J := (I.lift a b).graph
  let F := siblings z
  have l : J.Link z (J.left z) (J.right z) := Or.inl ⟨rfl,rfl⟩
  have le := eft.2 F (subset_univ _) ((sibling_size z).trans budget) (J.left z) (J.right z)
  have direct : J.dist (fun _ => 1) (univ \ F) (J.left z) (J.right z) ≤ 1 :=
    edge l (mem_sdiff.mpr ⟨mem_univ _,notMem_erase _ _⟩)
  have lo : (15 : ℝ≥0∞) ≤ J.dist (fun _ => 1) (H \ F) (J.left z) (J.right z) := by
    apply le_iInf
    rintro ⟨p,w,i⟩
    have len : 15 ≤ p.length := I.lemmaB4 girth z w
      (fun m => hz (mem_sdiff.mp (i _ m)).1) (fun d m => (mem_sdiff.mp (i d m)).2)
    have eq : cost (fun _ => (1 : ℝ≥0∞)) p = p.length := by
      simp [cost,List.map_const']
    change _ ≤ cost _ p
    rw [eq]
    exact_mod_cast len
  have h : (15 : ℝ≥0∞) ≤ r := (lo.trans le).trans (by
    simpa using mul_le_mul_of_nonneg_left direct (show (0 : ℝ≥0∞) ≤ r from bot_le))
  have bad : 15 ≤ r := by exact_mod_cast h
  omega

end Incidence
end PartialEFT
