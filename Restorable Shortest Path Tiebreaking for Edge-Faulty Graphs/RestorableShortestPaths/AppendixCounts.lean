import RestorableShortestPaths.AppendixTree
import RestorableShortestPaths.CoreSize
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace RestorableShortestPaths.AppendixTree

/-- Actual distinct vertices of the finite comb, in chronological word order.
The local stem contains the proper prefixes of its d branch words. Each
child-root word belongs to the corresponding recursive copy. -/
def stems (d : ℕ) : Finset Node :=
  Finset.univ.biUnion fun i : Fin d =>
    Finset.univ.image fun k : Fin d => (block i).take k.val

def nodes : List ℕ → Finset Node
  | [] => {[]}
  | d::ds => stems d ∪ Finset.univ.biUnion fun i : Fin d =>
      (nodes ds).image (block i ++ ·)

def terminals : List ℕ → Finset Node
  | [] => {[]}
  | d::ds => Finset.univ.biUnion fun i : Fin d =>
      (terminals ds).image (block i ++ ·)

theorem stems_bound (d : ℕ) : (stems d).card ≤ d*d := by
  unfold stems
  apply Finset.card_biUnion_le_card_mul _ _ d (fun i _ => ?_) |>.trans
  · simp
  · exact Finset.card_image_le.trans_eq (by simp)

theorem nodes_bound (d : ℕ) (ds : List ℕ) :
    (nodes (d::ds)).card ≤ d*d+d*(nodes ds).card := by
  refine (Finset.card_union_le ..).trans (Nat.add_le_add (stems_bound d) ?_)
  apply Finset.card_biUnion_le_card_mul _ _ (nodes ds).card (fun _ _ => Finset.card_image_le) |>.trans
  simp

theorem terminals_card (ds : List ℕ) : (terminals ds).card=ds.prod := by
  induction ds with
  | nil => simp [terminals]
  | cons d ds ih =>
    unfold terminals
    rw [Finset.card_biUnion]
    · simp [Finset.card_image_of_injective _ (List.append_right_injective _),ih]
    · intro i _ j _ hne
      apply Finset.disjoint_left.mpr
      rintro a ha hb
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨w,_,eq⟩ := Finset.mem_image.mp hb
      exact hne (block_injective (List.append_inj eq ((block_length j).trans (block_length i).symm)).1).symm

theorem terminal_iff {ds : List ℕ} {w : Node} :
    w ∈ terminals ds ↔ ∃ p : Leaf ds, p.word=w := by
  induction ds generalizing w with
  | nil =>
    constructor
    · intro h; exact ⟨.stop,by simpa [terminals,Leaf.word] using (show w=[] by simpa [terminals] using h).symm⟩
    · rintro ⟨p,rfl⟩; cases p; simp [Leaf.word,terminals]
  | cons d ds ih =>
    constructor
    · intro h
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨p,rfl⟩ := ih.mp hv
      exact ⟨.branch i p,rfl⟩
    · rintro ⟨p,rfl⟩
      cases p with
      | branch i p => exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
          Finset.mem_image.mpr ⟨p.word,ih.mpr ⟨p,rfl⟩,rfl⟩⟩

/-- Exact perfect-power widths avoid the ambiguity of repeated square roots.
For positive f the top comb width is t^(2^(f-1)). -/
def widths (t : ℕ) : ℕ → List ℕ
  | 0 => []
  | f+1 => t^(2^f) :: widths t f

@[simp] theorem widths_length (t f : ℕ) : (widths t f).length=f := by
  induction f with
  | zero => rfl
  | succ f ih => simp [widths,ih]

theorem widths_product (t f : ℕ) : (widths t f).prod=t^(2^f-1) := by
  induction f with
  | zero => simp [widths]
  | succ f ih =>
    simp only [widths,List.prod_cons,ih,←pow_add]
    congr 1
    have h : 0 < 2^f := Nat.two_pow_pos _
    rw [pow_succ]; omega

/-- Upper bound in the proof of Observation 1(c), on the actual finite
vertex set, including the one-vertex graph for f=0. -/
theorem widths_vertices {t : ℕ} (ht : 1 ≤ t) (f : ℕ) :
    (nodes (widths t f)).card ≤ (f+1)*t^(2^f) := by
  induction f with
  | zero => simpa [widths,nodes] using ht
  | succ f ih =>
    refine (nodes_bound _ _).trans ((Nat.add_le_add_left (Nat.mul_le_mul_left _ ih) _).trans ?_)
    rw [pow_succ 2 f,pow_mul,pow_two]
    ring_nf
    exact Nat.le_refl _

theorem prefix_node {ds : List ℕ} (p : Leaf ds) (k : ℕ) : p.word.take k ∈ nodes ds := by
  induction p generalizing k with
  | stop => simp [Leaf.word,nodes]
  | @branch d ds i p ih =>
    change (block i ++ p.word).take k ∈ stems d ∪ _
    by_cases h : k < d
    · apply Finset.mem_union_left
      rw [List.take_append_of_le_length (show k ≤ (block i).length by simpa using h.le)]
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image.mpr
        ⟨⟨k,h⟩,Finset.mem_univ _,rfl⟩⟩
    · apply Finset.mem_union_right
      rw [List.take_append,List.take_of_length_le (show (block i).length ≤ k by
        rw [block_length]; omega)]
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image.mpr
        ⟨_,ih _,rfl⟩⟩

theorem mem_of_prefix {ds : List ℕ} {a : Node} (p : Leaf ds) (h : a <+: p.word) :
    a ∈ nodes ds := by
  simpa only [←List.prefix_iff_eq_take.mp h] using prefix_node p a.length

theorem label_realized {ds : List ℕ} (p : Leaf ds) :
    ∀ a ∈ p.labels, ∃ q : Leaf ds, a <+: q.word := by
  induction p with
  | stop => simp [Leaf.labels]
  | @branch d ds i p ih =>
    intro a ha
    have child : ∀ a ∈ p.labels.map (block i ++ ·), ∃ q : Leaf (d::ds), a <+: q.word := by
      rintro z hz
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
      obtain ⟨q,hq⟩ := ih v hv
      exact ⟨.branch i q,(block_prefix i i v q.word).mpr ⟨rfl,hq⟩⟩
    unfold Leaf.labels at ha
    split at ha
    · rename_i hi
      rcases List.mem_cons.mp ha with rfl|h
      · let j : Fin d := ⟨i.val+1,hi⟩
        exact ⟨.branch j p,(blocks_cross i j p.word).mpr (Nat.lt_succ_self _)⟩
      · exact child _ h
    · exact child _ ha

theorem widths_depth {t : ℕ} (ht : 2 ≤ t) (f : ℕ) :
    (widths t (f+1)).sum ≤ 2*t^(2^f) := by
  induction f with
  | zero => simp [widths]; omega
  | succ f ih =>
    change t^(2^(f+1))+(widths t (f+1)).sum ≤ _
    have he : 2^(f+1) = 2^f * 2 := pow_succ 2 f
    rw [he,pow_mul,pow_two]
    have hb : 2 ≤ t^(2^f) := by
      have hpow := Nat.pow_le_pow_right (show 0<t by omega) (show 1 ≤ 2^f from Nat.two_pow_pos f)
      exact ht.trans (by simpa only [pow_one] using hpow)
    nlinarith [Nat.mul_le_mul_right (t^(2^f)) hb]

/-- On the stated perfect-power parameter sequence these are the depth, leaf
count, and an upper bound for the vertex count of the finite construction. -/
theorem observation1_power_parameters {t : ℕ} (ht : 2 ≤ t) (f : ℕ) :
    let ds := widths t (f+1)
    let d := t^(2^f)
    (∀ p : Leaf ds, p.path.length ≤ 2*d) ∧
    (terminals ds).card=t^(2^(f+1)-1) ∧ (nodes ds).card ≤ 2*(f+1)*d^2 := by
  intro ds d
  refine ⟨fun p => (uniform_path_length p).le.trans (widths_depth ht f),?_,?_⟩
  · exact (terminals_card ds).trans (widths_product t (f+1))
  · have h := widths_vertices (t := t) (by omega) (f+1)
    change (nodes (widths t (f+1))).card ≤ 2*(f+1)*(t^(2^f))^2
    rw [pow_succ 2 f,pow_mul] at h
    exact h.trans (Nat.mul_le_mul_right _ (by omega))

end RestorableShortestPaths.AppendixTree
