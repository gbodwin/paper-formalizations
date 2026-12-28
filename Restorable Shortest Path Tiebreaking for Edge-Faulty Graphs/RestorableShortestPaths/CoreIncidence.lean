import RestorableShortestPaths.Core
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Signed incidence of paths

An edge may be traversed in either direction. For an arbitrary list of
edge labels, the perturbation of a path is the dot product of the labels
with the path's signed incidence vector. The vector encodes a simple path
injectively when its endpoints are fixed. No isolation estimate is assumed.
-/

namespace RestorableShortestPaths.Incidence

universe u v

variable {V : Type u} {ι : Type v} {G : Graph V} {s t : V}
  {p q : Route V} {edge : ι → Arc V} {m : Nat}

def Cover (G : Graph V) (edge : ι → Arc V) : Prop :=
  ∀ {s t}, G.adj s t → ∃ i, SameEdge (edge i) (s,t)

theorem Cover.without (h : Cover G edge) (F : Route V) : Cover (G.without F) edge :=
  fun hadj => h ((Graph.without_adj F).mp hadj).1

variable [DecidableEq V]

def signed (edge : ι → Arc V) (p : Route V) (i : ι) : ℤ := Ternary.digit (edge i) p

theorem bounded (edge : ι → Arc V) (hs : Simple t p) (i : ι) :
    -1 ≤ signed edge p i ∧ signed edge p i ≤ 1 :=
  Ternary.bounded hs.nodup (edge i)

theorem injective (he : Cover G edge) (hw : Walk G s t p) (hw' : Walk G s t q)
    (hp : Simple t p) (hq : Simple t q) (heq : signed edge p = signed edge q) : p = q := by
  apply hp.eq_of_subset hq hw hw'
  intro a hm
  obtain ⟨i,h⟩ := he (hw.mem_adj hm)
  have hi : Ternary.digit (edge i) p = Ternary.digit (edge i) q := congrFun heq i
  have hd : Ternary.digit a p = Ternary.digit a q := by
    change a = edge i ∨ a = (edge i).swap at h
    rcases h with h | h
    · rw [h,hi]
    · rw [h,Ternary.digit_swap,Ternary.digit_swap,hi]
  exact Ternary.mem_digit_one hq.nodup (hd ▸ Ternary.digit_one hp hw hm)

/-- A three-symbol encoding. The modulo only affects nonsimple walks. -/
def vector (edge : Fin m → Arc V) (p : Route V) (i : Fin m) : Fin 3 :=
  ⟨(signed edge p i + 1).toNat % 3,Nat.mod_lt _ (by decide)⟩

theorem vector_eq (edge : Fin m → Arc V) (hs : Simple t p) (i : Fin m) :
    ((vector edge p i).val : ℤ) - 1 = signed edge p i := by
  have hh := bounded edge hs i
  unfold vector
  dsimp only
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem vector_injective {edge : Fin m → Arc V} (he : Cover G edge)
    (hw : Walk G s t p) (hw' : Walk G s t q) (hp : Simple t p) (hq : Simple t q)
    (heq : vector edge p = vector edge q) : p = q := by
  apply injective he hw hw' hp hq
  funext i
  rw [← vector_eq edge hp i,← vector_eq edge hq i,heq]

variable [Fintype ι]

def delta (edge : ι → Arc V) (label : ι → ℤ) (a : Arc V) : ℤ :=
  ∑ i, label i * Ternary.direction (edge i) a

theorem cost_eq (edge : ι → Arc V) (label : ι → ℤ) (p : Route V) :
    cost (delta edge label) p = ∑ i, signed edge p i * label i := by
  unfold signed Ternary.digit
  induction p with
  | nil => simp
  | cons a p ih =>
    simp only [cost_cons,ih,Int.add_mul,Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => Int.mul_comm _ _)

theorem anti (G : Graph V) (edge : ι → Arc V) (label : ι → ℤ) :
    Antisymmetric G (delta edge label) := by
  intro x y _
  change delta edge label (x,y) + delta edge label (x,y).swap = 0
  simp only [delta,Ternary.direction_swap,Int.mul_neg,Finset.sum_neg_distrib,add_neg_cancel]

theorem cost_vector (edge : Fin m → Arc V) (label : Fin m → ℤ) (hs : Simple t p) :
    cost (delta edge label) p = ∑ i, (((vector edge p i).val : ℤ) - 1) * label i := by
  simp only [cost_eq,vector_eq edge hs]

def paths (G : Graph V) (edge : Fin m → Arc V) (s t : V) : Set (Fin m → Fin 3) :=
  {x | ∃ p, Shortest G s t p ∧ vector edge p = x}

def score (label : Fin m → ℤ) (x : Fin m → Fin 3) : ℤ :=
  ∑ i, ((x i).val - 1 : ℤ) * label i

def Unique (A : Set (Fin m → Fin 3)) (label : Fin m → ℤ) : Prop :=
  ∀ x y, (x ∈ A ∧ ∀ z ∈ A, score label x ≤ score label z) →
    (y ∈ A ∧ ∀ z ∈ A, score label y ≤ score label z) → x = y

variable {E : Fin m → Arc V} {W base : ℤ} {label : Fin m → ℤ}

theorem cost_bound (E : Fin m → Arc V) (hW : 0 ≤ W)
    (hlabel : ∀ i, -W ≤ label i ∧ label i ≤ W) (hs : Simple t p) :
    -((m : ℤ) * W) ≤ cost (delta E label) p ∧ cost (delta E label) p ≤ (m : ℤ) * W := by
  have hmul (i : Fin m) : -W ≤ signed E p i * label i ∧ signed E p i * label i ≤ W := by
    have := bounded E hs i
    have := hlabel i
    have h : signed E p i = -1 ∨ signed E p i = 0 ∨ signed E p i = 1 := by omega
    rcases h with h | h | h <;> rw [h] <;> simp only [neg_one_mul,zero_mul,one_mul] <;> omega
  rw [cost_eq]
  constructor
  · have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hmul i).1)
    simpa using h
  · have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hmul i).2)
    simpa using h

theorem positive (G : Graph V) (E : Fin m → Arc V) (hW : 0 ≤ W)
    (hlabel : ∀ i, -W ≤ label i ∧ label i ≤ W) (hb : 2 * (m : ℤ) * W < base) :
    Positive G (perturbed base (delta E label)) := by
  intro x y hadj
  have hne : x ≠ y := fun h => G.loopless (h ▸ hadj)
  have hs : Simple y [(x,y)] := by simp [Simple,vertices,hne]
  have hh := cost_bound E hW hlabel hs
  rw [cost_single] at hh
  have hm := Int.mul_nonneg (Int.natCast_nonneg m) hW
  rw [mul_assoc] at hb
  unfold perturbed
  omega

omit [DecidableEq V] in
theorem int_cost (base : ℤ) (δ : Arc V → ℤ) (p : Route V) :
    cost (perturbed base δ) p = base * p.length + cost δ p := by
  induction p with
  | nil => simp
  | cons a p ih =>
    rw [cost_cons,cost_cons,ih,perturbed,List.length_cons,Int.natCast_add_one,
      Int.mul_add, Int.mul_one]
    omega

theorem refines (G : Graph V) (E : Fin m → Arc V) (hW : 0 ≤ W)
    (hlabel : ∀ i, -W ≤ label i ∧ label i ≤ W) (hb : 2 * (m : ℤ) * W < base) :
    RefinesHops G (perturbed base (delta E label)) := by
  intro s t p q _ _ hp hq hl
  have hp' := cost_bound E hW hlabel hp
  have hq' := cost_bound E hW hlabel hq
  have hm := Int.mul_nonneg (Int.natCast_nonneg m) hW
  rw [mul_assoc] at hb
  have hmul := Int.mul_le_mul_of_nonneg_left (a := (p.length : ℤ) + 1)
    (b := q.length) (by omega) (c := base) (by omega)
  rw [Int.mul_add,Int.mul_one] at hmul
  rw [int_cost,int_cost]
  omega

/-- An isolated signed minimum among the originally hop-shortest paths is
enough. We need not isolate any longer paths. The scale depends on m, and
the labels need not have a special distribution. -/
theorem opt_if_unique (he : Cover G E) (hW : 0 ≤ W)
    (hlabel : ∀ i, -W ≤ label i ∧ label i ≤ W) (hb : 2 * (m : ℤ) * W < base)
    (hr : Reach G s t) (hu : Unique (paths G E s t) label) :
    ∃ p, Opt G (perturbed base (delta E label)) s t p := by
  obtain ⟨p,hp,hm⟩ := exists_minimum (P := Shortest G s t)
    (fun p => (cost (delta E label) p + m * W).toNat) hr.shortest
  have hmin : ∀ q, Shortest G s t q → cost (delta E label) p ≤ cost (delta E label) q := by
    intro q hq
    have := hm q hq
    have := cost_bound E hW hlabel hq.simple
    omega
  have hvec : vector E p ∈ paths G E s t ∧
      ∀ z ∈ paths G E s t, score label (vector E p) ≤ score label z := by
    refine ⟨⟨p,hp,rfl⟩,?_⟩
    rintro z ⟨r,hr,rfl⟩
    have hh := hmin _ hr
    rw [cost_vector E label hp.simple,cost_vector E label hr.simple] at hh
    exact hh
  have href : RefinesHops G (perturbed base (delta E label)) := refines G E hW hlabel hb
  refine ⟨p,SimpleOpt.toOpt ⟨hp,?_,?_⟩ (Positive.cycles (positive G E hW hlabel hb))⟩
  · intro q hq hs
    rcases (hp.min q hq).eq_or_lt with heq | hlt
    · have := hmin q ⟨hq,fun r hr => heq ▸ hp.min _ hr⟩
      rw [int_cost,int_cost,heq]
      omega
    · exact (href hp.walk hq hp.simple hs hlt).le
  · intro q hq hs hle
    have hn : ¬ p.length < q.length := fun hl => not_le.mpr (href hp.walk hq hp.simple hs hl) hle
    have heq := (hp.min q hq).antisymm (le_of_not_gt hn)
    have hq' : Shortest G s t q := ⟨hq,fun r hr => heq ▸ hp.min _ hr⟩
    rw [int_cost,int_cost,heq] at hle
    have hle' : cost (delta E label) q ≤ cost (delta E label) p := by omega
    rw [cost_vector E label hs,cost_vector E label hp.simple] at hle'
    exact vector_injective he hq hp.walk hs hp.simple
      (hu _ _ ⟨⟨q,hq',rfl⟩,fun z hz => le_trans hle' (hvec.2 z hz)⟩ hvec)

end RestorableShortestPaths.Incidence
