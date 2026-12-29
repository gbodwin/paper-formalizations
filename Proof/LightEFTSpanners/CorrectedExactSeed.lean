import LightEFTSpanners.CorrectedRawSeed
import Mathlib.Data.List.Sublists
import Mathlib.Data.Finset.Powerset

/-! A reference implementation for the full relative cut system.
Exponential enumeration makes both optimization and cut feasibility
executable. The polynomial-time solver obligation is separate. -/
namespace LightEFTSpanners.Raw.Reference
open SimpleGraph LightSpanners SeedRounding ConnectivityCuts Finset
variable {n : ℕ}

def crosses (S : Finset (Fin n)) : Key n → Bool :=
  Sym2.lift ⟨fun u v => decide ((u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S)),
    fun u v => by apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; exact or_comm⟩

def cut (xs : List (Row n)) (S : Finset (Fin n)) :=
  (keys xs).filter fun e => crosses S e

def feasible (xs : List (Row n)) (q : ℕ) (F : Finset (Key n)) : Bool :=
  decide (∀ S ∈ (univ : Finset (Fin n)).powerset,
    min (q+1) (cut xs S).card ≤ (cut xs S ∩ F).card)

def options (xs : List (Row n)) (q : ℕ) :=
  ((xs.map Row.key).sublists.map List.toFinset).filter (feasible xs q)

def cost (xs : List (Row n)) (F : Finset (Key n)) := ∑ e ∈ F, weight xs e

def choose {α : Type*} (w : α → ℚ) (a : α) (xs : List α) :=
  xs.foldr (fun x y => if w x < w y then x else y) a

def exactSeed (xs : List (Row n)) (q : ℕ) : SeedData n :=
  (choose (cost xs) (keys xs) (options xs q),0)

theorem choose_spec {α : Type*} (w : α → ℚ) (a : α) (xs : List α) :
    (choose w a xs = a ∨ choose w a xs ∈ xs) ∧
    ∀ x ∈ xs, w (choose w a xs) ≤ w x := by
  induction xs with
  | nil => simp [choose]
  | cons b xs ih =>
    rw [show choose w a (b::xs) =
        if w b < w (choose w a xs) then b else choose w a xs from rfl]
    split
    · rename_i h
      refine ⟨Or.inr (List.mem_cons_self ..),fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hm
      · exact le_rfl
      · exact h.le.trans (ih.2 _ hm)
    · rename_i h
      refine ⟨ih.1.imp_right (List.mem_cons_of_mem _),fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hm
      · exact le_of_not_gt h
      · exact ih.2 _ hm

attribute [local instance] Classical.propDecidable
variable {xs : List (Row n)}

theorem cut_eq (hv : Valid xs) (S : Finset (Fin n)) :
    cut xs S = edges (graph xs) ↑S := by
  ext ⟨u,v⟩
  simp only [cut,keys_eq hv,mem_filter,crosses,Sym2.lift_mk,decide_eq_true_eq,
    mem_edges_pair,mem_edgeFinset,mem_coe]
  rfl

theorem feasible_iff (hv : Valid xs) (q : ℕ) (F : Finset (Key n)) :
    feasible xs q F = true ↔ Covers (cuts (graph xs)) (q+1) F := by
  rw [feasible,decide_eq_true_eq]
  constructor
  · intro h D hd
    obtain ⟨S,rfl⟩ := hd
    have hs := h S.toFinset (mem_powerset.mpr (subset_univ _))
    rwa [cut_eq hv,Set.coe_toFinset] at hs
  · intro h S _
    rw [cut_eq hv]
    exact h _ ⟨S,rfl⟩

theorem mem_options (hv : Valid xs) (q : ℕ) (F : Finset (Key n)) :
    F ∈ options xs q ↔ F ⊆ (graph xs).edgeFinset ∧ Covers (cuts (graph xs)) (q+1) F := by
  rw [options,List.mem_filter,feasible_iff hv,← keys_eq hv]
  apply and_congr_left'
  constructor
  · intro h
    obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp h
    exact fun _ he => List.mem_toFinset.mpr ((List.mem_sublists.mp hy).subset (List.mem_toFinset.mp he))
  · intro h
    refine List.mem_map.mpr ⟨(restrictRows xs F).map Row.key, List.mem_sublists.mpr
      (List.Sublist.map _ List.filter_sublist),?_⟩
    ext e
    rw [List.mem_toFinset,restrict_mem h]

theorem exact_minimum (hv : Valid xs) (q : ℕ) :
    let F := (exactSeed xs q).1
    (edgeGraph F).edgeFinset = F ∧
      IsMinimumFTPreserver (graph xs) (edgeGraph F) (realWeight xs) q := by
  let F := (exactSeed xs q).1
  obtain ⟨hm,hcost⟩ := choose_spec (cost xs) (keys xs) (options xs q)
  have hopt : F ∈ options xs q := by
    rcases hm with hm | hm
    · change choose _ _ _ ∈ _
      rw [hm,mem_options hv,keys_eq hv]
      exact ⟨Subset.rfl,covers_of_preserver (self_connectivity_preserver _ _)⟩
    · exact hm
  obtain ⟨hsub,hc⟩ := (mem_options hv q F).mp hopt
  have he : (edgeGraph F).edgeFinset = F := by
    ext e
    rw [mem_edgeFinset,mem_edgeGraph]
    exact ⟨And.left,fun h => ⟨h,(graph xs).not_isDiag_of_mem_edgeFinset (hsub h)⟩⟩
  have hl : edgeGraph F ≤ graph xs := by
    intro a b hab
    exact mem_edgeFinset.mp (hsub ((mem_edgeGraph _ s(a,b)).mp hab).1)
  refine ⟨he,preserver_of_covers hl (he.symm ▸ hc),?_⟩
  intro R hr
  have h : cost xs F ≤ cost xs R.edgeFinset :=
    hcost _ ((mem_options hv q _).mpr ⟨edgeFinset_mono hr.1,covers_of_preserver hr⟩)
  have hw := (Rat.cast_le (K:=ℝ)).mpr h
  unfold cost at hw
  push_cast at hw
  change totalWeight (edgeGraph F) _ ≤ _
  unfold totalWeight
  rw [he]
  exact hw

theorem exact_seedOK (hv : Valid xs) (q : ℕ) :
    seedOK xs q (exactSeed xs q) := by
  obtain ⟨he,hq,hmin⟩ := exact_minimum hv q
  refine ⟨he,hq,Nat.zero_le _,fun R hr => (hmin R hr).trans ?_⟩
  rw [two_mul]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => real_nonneg hv i)

end LightEFTSpanners.Raw.Reference
