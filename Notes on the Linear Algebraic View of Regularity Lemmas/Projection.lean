import Notes.Matrix

/-! Exact rational orthogonalization. Repeated and zero directions are permitted. -/
namespace Sketch
open Notes
variable {m n : ℕ}
abbrev Q (m n : ℕ) := Matrix (Fin m) (Fin n) ℚ
abbrev R (m n : ℕ) := Mat (Fin m) (Fin n)

def dot (A B : Q m n) := ∑ i, ∑ j, A i j * B i j
def line (A D : Q m n) := (dot A D / dot D D) • D
def sweep (D : Q m n) (L : List (Q m n)) := L.map fun M => M - line M D

/-- Fuel equals the number of directions, including any dependent directions. -/
def fit (A : Q m n) : ℕ → List (Q m n) → Q m n
  | 0, _ => 0
  | _+1, [] => 0
  | j+1, D::L => line A D + fit A j (sweep D L)

noncomputable section
def embed (A : Q m n) : R m n := Matrix.of fun i j => (A i j : ℝ)
abbrev g (m n : ℕ) := frob (Fin m) (Fin n)
@[simp] theorem embed_zero : embed (0 : Q m n) = 0 := by ext; simp [embed]
@[simp] theorem embed_add (A B : Q m n) : embed (A+B) = embed A + embed B := by
  ext; simp [embed]
@[simp] theorem embed_sub (A B : Q m n) : embed (A-B) = embed A - embed B := by
  ext; simp [embed]
@[simp] theorem embed_smul (A : Q m n) (a : ℚ) : embed (a • A) = (a:ℝ) • embed A := by
  ext; simp [embed]
theorem dot_cast (A B : Q m n) : (dot A B : ℝ) = (g m n).dot (embed A) (embed B) := by
  change _ = ∑ i, ∑ j, (A i j : ℝ) * (B i j : ℝ)
  simp [dot]

theorem line_correct (A D : Q m n) :
    (g m n).dot (embed (line A D)) (embed D) = (g m n).dot (embed A) (embed D) := by
  by_cases hz : (g m n).dot (embed D) (embed D) = 0
  · rw [(g m n).definite _ hz, Geometry.comm, Geometry.zero_left,
        Geometry.comm, Geometry.zero_left]
  rw [line,embed_smul,Geometry.scale,Rat.cast_div,dot_cast,dot_cast]
  exact div_mul_cancel₀ _ hz

def perp (Z : R m n) : Submodule ℝ (R m n) where
  carrier := {X | (g m n).dot X Z = 0}
  zero_mem' := Geometry.zero_left _ _
  add_mem' := by
    intro X Y hx hy
    exact (Geometry.add _ _ _ _).trans (by rw [show (g m n).dot X Z = 0 from hx,
      show (g m n).dot Y Z = 0 from hy, add_zero])
  smul_mem' := by
    intro a X hx
    exact (Geometry.scale _ _ _ _).trans (by rw [show (g m n).dot X Z = 0 from hx, mul_zero])

theorem fit_mem (A : Q m n) (K : Submodule ℝ (R m n)) (j : ℕ) (L : List (Q m n))
    (h : ∀ D ∈ L, embed D ∈ K) : embed (fit A j L) ∈ K := by
  induction j generalizing L with
  | zero => simp [fit]
  | succ j ih =>
    cases L with
    | nil => simp [fit]
    | cons D L =>
      rw [fit,embed_add,line,embed_smul]
      refine K.add_mem (K.smul_mem _ (h _ (by simp))) (ih _ ?_)
      intro M hm
      obtain ⟨N,hn,rfl⟩ := List.mem_map.mp hm
      rw [embed_sub,line,embed_smul]
      exact K.sub_mem (h _ (by simp [hn])) (K.smul_mem _ (h _ (by simp)))

theorem fit_perp (A : Q m n) (j : ℕ) (L : List (Q m n)) (hj : L.length ≤ j) :
    ∀ M ∈ L, (g m n).dot (embed A - embed (fit A j L)) (embed M) = 0 := by
  induction j generalizing L with
  | zero =>
    have he : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [he]
  | succ j ih =>
    cases L with
    | nil => simp
    | cons D L =>
      let B := fit A j (sweep D L)
      have hb : (g m n).dot (embed B) (embed D) = 0 := by
        apply fit_mem A (perp (embed D))
        intro M hm
        obtain ⟨N,_,rfl⟩ := List.mem_map.mp hm
        change (g m n).dot (embed (N - line N D)) (embed D) = 0
        rw [embed_sub,Geometry.sub,line_correct,sub_self]
      let Z := embed A - (embed (line A D) + embed B)
      have hz : (g m n).dot Z (embed D) = 0 := by
        unfold Z
        rw [Geometry.sub,Geometry.add,hb,line_correct]
        ring
      intro M hm
      rw [fit,embed_add]
      change (g m n).dot Z (embed M) = 0
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hz
      have hp : (g m n).dot (embed M - embed (line M D)) (embed D) = 0 := by
        rw [Geometry.sub,line_correct,sub_self]
      have hi := ih (sweep D L) (by simpa [sweep] using hj) (M - line M D)
        (List.mem_map.mpr ⟨M,hm,rfl⟩)
      rw [embed_sub] at hi
      have hq : (g m n).dot Z (embed M - embed (line M D)) = 0 := by
        change (g m n).dot (embed A - (embed (line A D) + embed B)) _ = _
        rw [add_comm, ← sub_sub,Geometry.sub,hi,zero_sub,neg_eq_zero,
            line,embed_smul,Geometry.scale,Geometry.comm _ (embed D),hp,mul_zero]
      rw [Geometry.comm,Geometry.sub,line,embed_smul,Geometry.scale,
          Geometry.comm _ (embed D),hz,mul_zero,sub_zero,Geometry.comm] at hq
      exact hq

theorem fit_orth (A : Q m n) (j : ℕ) (L : List (Q m n)) (hj : L.length ≤ j) :
    (g m n).dot (embed A) (embed (fit A j L)) =
      (g m n).dot (embed (fit A j L)) (embed (fit A j L)) := by
  rw [← sub_eq_zero,← Geometry.sub,Geometry.comm]
  apply fit_mem A (perp _)
  intro M hm
  exact ((g m n).comm _ _).trans (fit_perp A j L hj M hm)
end
end Sketch
