import MLWAS.RealGraph
namespace MLWAS.Continuous
open Finset
noncomputable section
open scoped Classical
variable {V : Type} {G : Graph V} {H F K : Edges V} {x y z : V}
  {S : Finset V} {d t i j : ℝ} {a b k c N : ℕ} {D : Trip G}
def Within (G : Graph V) (H : Edges V) (x y : V) (t : ℝ) :=
  ∃ d ≤ t, Walk G H x y d

def Best (G : Graph V) (H : Edges V) (x y : V) (t : ℝ) (J : Edges V) :=
  J ⊆ G.E ∧ Within G (H ∪ J) x y t ∧
    ∀ K ⊆ G.E, Within G (H ∪ K) x y t → J.card ≤ K.card

theorem best_exists (H : Edges V) (h : Within G G.E x y t) :
    ∃ J, Best G H x y t J := by
  let A := G.E.powerset.filter fun J => Within G (H ∪ J) x y t
  obtain ⟨d,m,w⟩ := h
  have a : G.E ∈ A :=
    mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,d,m,w.mono subset_union_right⟩
  obtain ⟨J,hJ,l⟩ := exists_min_image A Finset.card ⟨_,a⟩
  simp only [A,mem_filter,mem_powerset] at hJ l
  exact ⟨J,hJ.1,hJ.2,fun K sub r => l K ⟨sub,r⟩⟩

def patch (G : Graph V) (H : Edges V) (x y : V) (t : ℝ) :=
  if h : Within G G.E x y t then (best_exists H h).choose else ∅

def need (G : Graph V) (H : Edges V) (x y : V) (t : ℝ) :=
  (patch G H x y t).card

theorem patch_best (H : Edges V) (h : Within G G.E x y t) :
    Best G H x y t (patch G H x y t) := by
  rw [patch,dite_eq_left h]
  exact (best_exists H h).choose_spec

theorem patch_sub : patch G H x y t ⊆ G.E := by
  unfold patch
  split
  next h => exact (best_exists H h).choose_spec.1
  next => exact empty_subset _

theorem need_le : need G H x y t ≤ G.E.card := card_le_card patch_sub

theorem need_self : need G H x x t = 0 := by
  by_cases hp : 0 ≤ t
  · have h : Within G G.E x x t := ⟨0,hp,.nil _⟩
    exact Nat.eq_zero_of_le_zero ((patch_best H h).2.2 ∅ (empty_subset _)
      ⟨0,hp,.nil _⟩)
  have no : ¬ Within G G.E x x t := by
    rintro ⟨_,l,r⟩; exact hp ((nonneg Subset.rfl r).trans l)
  simp [need,patch,no]

theorem need_zero (h : Within G G.E x y t) (z : need G H x y t = 0) :
    Within G H x y t := by
  have e : patch G H x y t = ∅ := card_eq_zero.mp z
  simpa [e] using (patch_best H h).2.1

theorem step_need (h : Within G G.E x y i) (e : s(y,z) ∈ G.E)
    (w : i+G.w s(y,z) ≤ j) :
    need G H x z j ≤ need G H x y i + 1 ∧
    (s(y,z) ∈ H → need G H x z j ≤ need G H x y i) := by
  have endp : Within G G.E x z j := by
    obtain ⟨d,m,r⟩ := h
    exact ⟨_,(add_le_add m le_rfl).trans w,r.append (.edge e)⟩
  have best := (patch_best H endp).2.2
  let J := patch G H x y i
  obtain ⟨d,m,r⟩ := (patch_best H h).2.1
  constructor
  · have inc : H ∪ J ⊆ H ∪ insert s(y,z) J := union_subset_union_right (subset_insert ..)
    exact (best _ (insert_subset e patch_sub)
      ⟨_,(add_le_add m le_rfl).trans w,
        (r.mono inc).append (.edge (mem_union_right _ (mem_insert_self ..)))⟩).trans
      (card_insert_le ..)
  · intro he
    exact best J patch_sub ⟨_,(add_le_add m le_rfl).trans w,
      r.append (.edge (mem_union_left _ he))⟩


def dist0 (G : Graph V) (x y : V) : ℝ :=
  if h : ∃ k, Walk G G.E x y k then (shortest Subset.rfl h).choose else 0

theorem dist0_spec (h : Within G G.E x y i) :
    Walk G G.E x y (dist0 G x y) ∧ dist0 G x y ≤ i := by
  obtain ⟨k,hk,p⟩ := h
  have w : ∃ j, Walk G G.E x y j := ⟨_,p⟩
  rw [dist0,dite_eq_left w]
  obtain ⟨w,l⟩ := (shortest Subset.rfl w).choose_spec
  exact ⟨w,(l _ p).trans hk⟩

structure Live (D : Trip G) (v : V) (i : ℝ) : Prop where
  time : i ≤ limit D
  left : Within G G.E D.x v i
  right : Within G G.E D.y v (limit D - i)

theorem Live.window (h : Live D z i) :
    (dist0 G D.x z ≤ i ∧ i ≤ dist0 G D.x z+2*G.W) ∧
    (dist0 G D.y z ≤ limit D-i ∧ limit D-i ≤ dist0 G D.y z+2*G.W) := by
  obtain ⟨p,a⟩ := dist0_spec h.left
  obtain ⟨q,b⟩ := dist0_spec h.right
  have := D.shortest _ (p.append q.rev)
  have ht := h.time
  unfold limit at *
  constructor <;> constructor <;> linarith

def left (H : Edges V) (D : Trip G) (z : V) (i : ℝ) := need G H D.x z i
def right (H : Edges V) (D : Trip G) (z : V) (i : ℝ) := need G H D.y z (limit D-i)
def total (H : Edges V) (D : Trip G) (z : V) (i : ℝ) := left H D z i + right H D z i

def Miss (H : Edges V) (D : Trip G) := ¬ Within G H D.x D.y (limit D)

theorem positive (m : Miss H D) (h : Live D z i) : 0 < total H D z i := by
  by_contra! e
  unfold total left right at e
  obtain ⟨a,ha,p⟩ := need_zero (H := H) h.left (by omega)
  obtain ⟨b,hb,q⟩ := need_zero (H := H) h.right (by omega)
  have := h.time
  exact m ⟨_,by linarith,p.append q.rev⟩

def frac (a b : ℕ) : ℝ := (a:ℝ) / ((a:ℝ)+b)
def potential (H : Edges V) (D : Trip G) (z : V) (i : ℝ) :=
  frac (left H D z i) (right H D z i)

theorem gradient {a b c d u k : ℕ} (h : 0 < a+b) (g : 0 < c+d)
    (l : c ≤ a+u) (r : b ≤ d+u) (hk : k ≤ max (a+b) (c+d)) :
    (k:ℝ) * (frac c d - frac a b) ≤ u := by
  have h1 : 0 < (a:ℝ)+b := by exact_mod_cast h
  have h2 : 0 < (c:ℝ)+d := by exact_mod_cast g
  have ll : (c:ℝ) ≤ a+u := by exact_mod_cast l
  have rr : (b:ℝ) ≤ d+u := by exact_mod_cast r
  unfold frac
  field_simp
  have z : (k:ℝ)*((c:ℝ)*b-a*d) ≤ u*((a:ℝ)+b)*((c:ℝ)+d) := by
    rcases le_max_iff.mp hk with h3|h3
    · have h4 : (k:ℝ) ≤ a+b := by exact_mod_cast h3
      have p : (c:ℝ)*b-a*d ≤ u*((c:ℝ)+d) := by nlinarith
      exact (mul_le_mul_of_nonneg_left p (Nat.cast_nonneg k)).trans
        (by convert mul_le_mul_of_nonneg_right h4 (show 0 ≤ (u:ℝ)*(c+d) by positivity) using 1; ring)
    · have h4 : (k:ℝ) ≤ c+d := by exact_mod_cast h3
      have p : (c:ℝ)*b-a*d ≤ u*((a:ℝ)+b) := by nlinarith
      exact (mul_le_mul_of_nonneg_left p (Nat.cast_nonneg k)).trans
        (by convert mul_le_mul_of_nonneg_right h4 (show 0 ≤ (u:ℝ)*(a+b) by positivity) using 1; ring)
  linarith


theorem atStart (H : Edges V) (D : Trip G) : potential H D D.x 0 = 0 := by
  simp [potential,frac,left,need_self]

theorem atEnd (m : Miss H D) (hj : j ≤ limit D) (hw : Walk G G.E D.x D.y j) :
    potential H D D.y j = 1 := by
  have h : left H D D.y j ≠ 0 := by
    intro e
    obtain ⟨k,le,w⟩ := need_zero (H := H) (show Within G G.E D.x D.y j from ⟨_,le_rfl,hw⟩) e
    exact m ⟨_,le.trans hj,w⟩
  simp [potential,right,need_self,frac,h]

end
end MLWAS.Continuous

