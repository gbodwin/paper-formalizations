import UniqueShortestPaths.UndirectedFlow
import Mathlib.Data.List.Nodup

/-! Unoriented weighted systems are encoded by reversal orbits. The two
orientations of a path contribute together. For a reversal-fixed path the
same factor of two is applied on both sides of an equality. -/
noncomputable section
namespace UniqueShortestPaths
open scoped Classical
open Finset
variable {V I : Type*}

theorem Path.circuit_reverse {p : Path V} (h : p.Circuit) : p.reverse.Circuit := by
  obtain ⟨a,q,rfl,hne,ht,hq⟩ := h
  have hs := (simple_reverse q).mpr hq
  have h1 : q.reverse.source = a := by simpa using ht
  have h2 : q.reverse.target ≠ a := by simpa using hne.symm
  rw [reverse]
  generalize q.reverse = r at hs h1 h2 ⊢
  cases r with
  | last b => exact False.elim (h2 h1)
  | step b r =>
    change b = a at h1
    subst b
    refine ⟨a,r.snoc a,rfl,?_,target_snoc _ _,?_⟩
    · rw [source_snoc]
      exact (simple_proper hs).1
    · unfold Simple
      rw [nodes_snoc,List.nodup_append_comm]
      exact hs

def turn : Equiv.Perm (Atom V) where
  toFun p := ⟨p.val.reverse,p.property.imp (Path.simple_reverse _).mpr Path.circuit_reverse⟩
  invFun p := ⟨p.val.reverse,p.property.imp (Path.simple_reverse _).mpr Path.circuit_reverse⟩
  left_inv _ := Subtype.ext (Path.reverse_reverse _)
  right_inv _ := Subtype.ext (Path.reverse_reverse _)

@[simp] theorem turn_val (p : Atom V) : (turn p).val = p.val.reverse := rfl
@[simp] theorem turn_turn (p : Atom V) : turn (turn p) = p := Subtype.ext (Path.reverse_reverse _)

def reflect : Weights V →ₗ[ℝ] Weights V where
  toFun W q := W (turn q)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def orbit : Weights V →ₗ[ℝ] Weights V := LinearMap.id + reflect
theorem orbit_eq (W : Weights V) : orbit W = W + reflect W := rfl
theorem orbit_apply (W : Weights V) (q : Atom V) : orbit W q = W q + W (turn q) := rfl

/-- Sum over each distinct representative only once, even if a path is fixed
under reversal (for example, a two-edge return). -/
def classMass (W : Weights V) (p : Atom V) :=
  if turn p = p then W p else W p + W (turn p)

theorem orbit_eq_iff (A B : Weights V) :
    orbit A = orbit B ↔ ∀ p, classMass A p = classMass B p := by
  constructor
  · intro h p
    have he := congrFun h p
    rw [orbit_apply,orbit_apply] at he
    unfold classMass
    split
    · rename_i hp
      rw [hp] at he
      linarith only [he]
    exact he
  · intro h
    funext p
    rw [orbit_apply,orbit_apply]
    have he := h p
    unfold classMass at he
    split at he
    · rename_i hp
      rw [hp,he]
    exact he

@[simp] theorem reflect_twice (W : Weights V) : reflect (reflect W) = W := by
  funext p
  change W (turn (turn p)) = _
  rw [turn_turn]

@[simp] theorem reflect_point (p : Atom V) : reflect (point p) = point (turn p) := by
  funext q
  change point p (turn q) = _
  have he : turn q = p ↔ q = turn p := by
    constructor <;> intro h
    · rw [← h,turn_turn]
    · rw [h,turn_turn]
  simp [point,he]

def paired (P : I → Atom V) : Bool × I → Atom V
  | (false,i) => P i
  | (true,i) => turn (P i)

theorem paths_paired (P : I → Atom V) : paths (paired P) = both (paths P) := by
  funext j
  rcases j with ⟨_|_,i⟩ <;> rfl

theorem orbit_tally [Fintype I] (P : I → Atom V) :
    orbit (tally P) = tally (paired P) := by
  simp [orbit_eq,tally,Fintype.sum_prod_type,paired,map_sum,add_comm,sum_add_distrib]

def DistinctUpToReversal (P : I → Atom V) :=
  ∀ i j, P i = P j ∨ P i = turn (P j) → i = j

theorem paired_injective {P : I → Atom V} (hd : DistinctUpToReversal P)
    (hne : ∀ i, (P i).val.source ≠ (P i).val.target) :
    Function.Injective (paired P) := by
  have hn (i j : I) : P i ≠ turn (P j) := by
    intro h
    obtain rfl := hd i j (.inr h)
    have he := congrArg (fun p : Atom V => p.val.source) h
    exact hne i (by simpa using he)
  rintro ⟨_|_,i⟩ ⟨_|_,j⟩ he
  · exact Prod.ext rfl (hd i j (.inl he))
  · exact False.elim (hn i j he)
  · exact False.elim (hn j i he.symm)
  · exact Prod.ext rfl (hd i j (.inl (turn.injective he)))

variable [Fintype V]

theorem reflect_total (g : Path V → Vector V) (hg : ∀ p, g p.reverse = rev (g p))
    (W : Weights V) : total g (reflect W) = rev (total g W) := by
  rw [total_def,total_def,map_sum]
  refine (sum_congr rfl (fun q _ => ?_)).trans (Equiv.sum_comp turn
    (fun q => rev (W q • g q.val)))
  simp only [map_smul,turn_val,hg,rev_rev]
  rfl

theorem orbit_boundary (W : Weights V) : boundary (orbit W) = und (boundary W) := by
  rw [orbit_eq,map_add,boundary,reflect_total _ Path.boundary_reverse,und_eq]

/-- Positive weights on one or both representatives encode the same system
whenever their orbit totals agree. No symmetry assumption on the input. -/
def UReduced (W : Weights V) := 0 ≤ W ∧ Reduced (orbit W)

theorem averaged_reduced {A B : Weights V} (ha : Reduced (orbit A)) (hb : Reduced B)
    (he : boundary B = boundary (orbit A)) :
    UReduced ((2:ℝ)⁻¹ • B) ∧ und (boundary ((2:ℝ)⁻¹ • B)) = und (boundary A) := by
  obtain ⟨hl,hd⟩ := hb.split ha he
  have avg (g : Path V → Vector V) (hg : ∀ p, g p.reverse = rev (g p))
      (heq : total g B = total g (orbit A)) :
      total g (orbit ((2:ℝ)⁻¹ • B)) = total g (orbit A) := by
    rw [map_smul,map_smul,orbit_eq B,map_add,reflect_total _ hg,heq,
        orbit_eq A,map_add,reflect_total _ hg,map_add,rev_rev]
    module
  have hload := avg _ Path.flow_reverse hl
  have hdemand := avg _ Path.ends_reverse hd
  have hn : 0 ≤ (2:ℝ)⁻¹ • B := fun q => mul_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹) (hb.nn q)
  refine ⟨⟨hn,⟨fun q => add_nonneg (hn q) (hn (turn q)),?_,?_,?_⟩⟩,?_⟩
  · intro q hq
    rw [orbit_apply] at hq
    simp only [Pi.smul_apply,smul_eq_mul] at hq
    by_cases h : 0 < B q
    · exact hb.long q h
    have h' : 0 < B (turn q) := by linarith
    simpa using hb.long _ h'
  · unfold Covered load
    rw [hload]
    exact ha.covered
  · unfold Separate load demand
    rw [hload,hdemand]
    exact ha.separate
  · rw [← orbit_boundary,← orbit_boundary,boundary_eq,boundary_eq,load,demand,
        hload,hdemand]

end UniqueShortestPaths
