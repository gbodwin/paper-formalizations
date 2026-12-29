import PartialEFT.Basic
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace PartialEFT.Graph
open Finset
open scoped ENNReal
noncomputable section
variable {V E : Type} {G : Graph V E} {w : E → ℝ≥0∞}
  {H D F : Finset E} {s u t : V} {p : List E} {e : E} {r f b : ℕ}

def cost (w : E → ℝ≥0∞) (p : List E) := (p.map w).sum

def InGraph (G : Graph V E) (H : Finset E) (s t : V) (p : List E) :=
  G.Walk s t p ∧ ∀ e ∈ p, e ∈ H

def dist (G : Graph V E) (w : E → ℝ≥0∞) (H : Finset E) (s t : V) :=
  ⨅ p : {p // G.InGraph H s t p}, cost w p.val

theorem route (h : G.InGraph H s t p) : G.dist w H s t ≤ cost w p :=
  iInf_le (fun p : {p // G.InGraph H s t p} => cost w p.val) ⟨p,h⟩

theorem edge (h : G.Link e s t) (he : e ∈ H) : G.dist w H s t ≤ w e := by
  simpa [cost] using route (w := w) (H := H) (p := [e]) ⟨h.one, by simpa using he⟩

theorem tri : G.dist w H s t ≤ G.dist w H s u + G.dist w H u t := by
  apply ENNReal.le_iInf_add_iInf
  rintro ⟨p,i,h⟩ ⟨q,j,l⟩
  have m : G.InGraph H s t (p ++ q) := by
    refine ⟨i.append j, fun d hd => ?_⟩
    exact (List.mem_append.mp hd).elim (h d) (l d)
  simpa [cost] using route (w := w) m

theorem dist_mono (h : H ⊆ D) : G.dist w D s t ≤ G.dist w H s t := by
  apply le_iInf
  rintro ⟨p,i,j⟩
  exact route ⟨i, fun d hd => h (j d hd)⟩

theorem cost_le {a : ℝ≥0∞} (h : ∀ d ∈ p, w d ≤ a) : cost w p ≤ p.length * a := by
  induction p with
  | nil => simp [cost]
  | cons d p ih =>
    simp only [cost, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, add_comm _ a]
    exact add_le_add (h d (by simp)) (ih fun x hx => h x (by simp [hx]))

theorem scale (hr : 0 < r)
    (h : ∀ e ∈ D, ∀ s t, G.Link e s t → G.dist w H s t ≤ r * w e) :
    G.dist w H s t ≤ r * G.dist w D s t := by
  unfold dist
  rw [ENNReal.mul_iInf_of_ne (Nat.cast_ne_zero.mpr hr.ne') (ENNReal.natCast_ne_top r)]
  apply le_iInf
  rintro ⟨p,i,j⟩
  change G.dist w H s t ≤ r * cost w p
  induction i with
  | nil => simpa [cost] using route (w := w) (H := H) (p := []) ⟨.nil _,by simp⟩
  | @cons s u t e p l _ ih =>
    simp only [cost, List.map_cons, List.sum_cons, mul_add]
    exact tri.trans (add_le_add (h e (j e (by simp)) _ _ l)
      (ih fun d hd => j d (by simp [hd])))

variable [LinearOrder E]

def EFT (G : Graph V E) (w : E → ℝ≥0∞) (D H : Finset E) (f r : ℕ) :=
  H ⊆ D ∧ ∀ F ⊆ D, F.card ≤ f → ∀ s t, G.dist w (H \ F) s t ≤ r * G.dist w (D \ F) s t

def early (H : Finset E) (e : E) := H.filter (· < e)

open Classical in
def scan (A : Finset E → E → Prop) : List E → Finset E
  | [] => ∅
  | e :: p => let H := scan A p; if A H e then insert e H else H

def greedy (A : Finset E → E → Prop) (D : Finset E) :=
  scan A (D.sort (· ≤ ·)).reverse

variable {A : Finset E → E → Prop}

theorem scan_spec (ord : p.Pairwise (· > ·)) :
    (∀ d ∈ scan A p, d ∈ p) ∧ ∀ d ∈ p, (d ∈ scan A p ↔ A (early (scan A p) d) d) := by
  classical
  induction p with
  | nil => simp [scan]
  | cons e p ih =>
    obtain ⟨h,i⟩ := List.pairwise_cons.mp ord
    obtain ⟨sub,j⟩ := ih i
    have he : early (scan A (e::p)) e = scan A p := by
      ext d
      have lt : d ∈ scan A p → d < e := fun m => h d (sub d m)
      simp only [early,mem_filter,scan]
      split <;> grind
    constructor
    · intro d hd
      simp only [scan] at hd
      split at hd
      · exact List.mem_cons.mpr ((mem_insert.mp hd).imp_right (sub d))
      · exact List.mem_cons_of_mem _ (sub d hd)
    intro d hd
    rcases List.mem_cons.mp hd with rfl|m
    · rw [he]
      have ne : d ∉ scan A p := fun z => lt_irrefl _ (h d (sub d z))
      simp only [scan]
      split <;> simp_all
    · have lt : d < e := h d m
      have hx : early (scan A (e::p)) d = early (scan A p) d := by
        ext x
        simp only [early,mem_filter,scan]
        split <;> grind
      rw [hx, ← j d m]
      simp only [scan]
      split <;> simp [lt.ne]

theorem greedy_spec (A : Finset E → E → Prop) (D : Finset E) :
    greedy A D ⊆ D ∧ ∀ e ∈ D, (e ∈ greedy A D ↔ A (early (greedy A D) e) e) := by
  have h := scan_spec (A := A) (List.pairwise_reverse.mpr D.sortedLT_sort.pairwise)
  exact ⟨fun d hd => by simpa using h.1 d hd, fun d hd => h.2 d (by simpa using hd)⟩

def Cut (G : Graph V E) (H : Finset E) (e : E) (r : ℕ) (F : Finset E) :=
  ∀ p, G.InGraph (H \ F) (G.left e) (G.right e) p → r < p.length

structure Spec (G : Graph V E) (w : E → ℝ≥0∞) (f r b : ℕ)
    (A : Finset E → E → Prop) : Prop where
  yes : ∀ H e, (∀ d ∈ H, d < e) → A H e → ∃ F ⊆ H, F.card ≤ b ∧ G.Cut H e r F
  no : ∀ H e, (∀ d ∈ H, d < e) → ¬ A H e → ∀ F : Finset E, F.card ≤ f →
    ∀ s t, G.Link e s t → G.dist w (H \ F) s t ≤ r * w e

theorem correctness (hr : 0 < r) (spec : G.Spec w f r b A) (D : Finset E) :
    G.EFT w D (greedy A D) f r ∧ ∃ B, G.Strong (greedy A D) B (r+1) ∧
      B.card ≤ (greedy A D).card * b := by
  classical
  let H := greedy A D
  obtain ⟨sub,rule⟩ := greedy_spec A D
  have lt : ∀ e, ∀ d ∈ early H e, d < e := fun _ _ h => (mem_filter.mp h).2
  constructor
  · refine ⟨sub, fun F _ hf s t => scale hr ?_⟩
    intro e he x y l
    obtain ⟨hd,ne⟩ := mem_sdiff.mp he
    by_cases a : e ∈ H
    · exact (edge l (mem_sdiff.mpr ⟨a,ne⟩)).trans
        (le_mul_of_one_le_left (bot_le) (by exact_mod_cast hr))
    · apply le_trans _ (spec.no _ e (lt e) (mt (rule e hd).mpr a) F hf x y l)
      exact dist_mono (sdiff_subset_sdiff (filter_subset _ _) (Subset.refl _))
  have cuts : ∀ e, ∃ F : Finset E, F ⊆ early H e ∧ F.card ≤ b ∧
      (e ∈ H → G.Cut (early H e) e r F) := by
    intro e
    by_cases he : e ∈ H
    · obtain ⟨F,i,j,k⟩ := spec.yes _ _ (lt e) ((rule e (sub he)).mp he)
      exact ⟨F,i,j,fun _ => k⟩
    · exact ⟨∅,empty_subset _,by simp,fun a => (he a).elim⟩
  choose F inc bound cut using cuts
  let B := H.biUnion (fun e => (F e).image (Prod.mk e))
  refine ⟨B, ⟨?_,?_⟩, ?_⟩
  · intro z hz
    obtain ⟨e,he,h⟩ := mem_biUnion.mp hz
    obtain ⟨d,hd,rfl⟩ := mem_image.mp h
    exact ⟨he,(mem_filter.mp (inc e hd)).1,lt e _ (inc e hd)⟩
  · intro e he s t l p i _ len hp
    by_contra! no
    have j : ∀ d ∈ p, d ∈ early H e \ F e := by
      intro d hd
      exact mem_sdiff.mpr ⟨mem_filter.mpr (hp d hd),fun a => no d hd
        (mem_biUnion.mpr ⟨e,he,mem_image.mpr ⟨d,a,rfl⟩⟩)⟩
    rcases l with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (Nat.not_lt_of_le (Nat.le_of_lt_succ len)) (cut e he p ⟨i,j⟩)
    · have z := cut e he p.reverse ⟨i.rev,fun d hd => j d (List.mem_reverse.mp hd)⟩
      simp only [List.length_reverse] at z
      omega
  · exact card_biUnion_le.trans (by
      simpa [smul_eq_mul] using sum_le_card_nsmul H
        (fun e => ((F e).image (Prod.mk e)).card) b
        (fun e _ => card_image_le.trans (bound e)))

end
end PartialEFT.Graph
