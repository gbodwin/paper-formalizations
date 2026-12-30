import Hierarchy.HighScale
set_option autoImplicit false
namespace Hierarchy.Upper
open scoped Classical
open Fintype
noncomputable section
variable {V : Type} [Fintype V] {G : Graph V} {γ K w R : ℕ}

theorem sequence (h : Girth G γ) (hg : 0 < γ) (hn : 0 < card V) (hk : 1 ≤ K)
    (hw : 0 < w) :
    ∃ (A : ℕ → Set V) (E : Edges V), A (K+1) = ∅ ∧ Local G (subgraph G E) (A 1) 1 0 γ ∧
      (E.card:ℝ) ≤ (7+2*γ : ℝ)*(card V*growthRate (card V) γ K w) ∧
      ∀ i, 1 ≤ i → i ≤ K → (pairs G (A i) (A (i+1))).card * weight w i ≤
        ⌊card V*growthRate (card V) γ K w⌋₊ := by
  let a := growthRate (card V) γ K w
  have ha : 1 ≤ a := rate_ge hn _ _ hw
  have hp : 0 < a := by linarith
  obtain ⟨B,E,cB,cE,b⟩ := cluster h hg hn ha
  let q := target (card V) γ w a
  let Pool (i : ℕ) := {T : Finset V // (T.card:ℝ) ≤ q i}
  have take (i : ℕ) (T : Pool i) : ∃ U : Pool (i+1),
      (pairs G T.val U.val).card * weight w (i+1) ≤ ⌊card V*a⌋₊ ∧
        (q (i+1) ≤ 1 → U.val = ∅) := by
    obtain ⟨U,_,c,g,e⟩ := pick G T.val T.property (by positivity : 0 < card V*a)
      (w := weight w (i+1)) (v := q (i+1)) (target_step hn hp _ _ _)
    exact ⟨⟨U,c⟩,g,e⟩
  choose next step using take
  let start : Pool 0 := ⟨B,by simpa [q,target,den] using cB⟩
  let T (i : ℕ) : Pool i := Nat.rec (motive := Pool) start next i
  have last : q K ≤ 1 := by
    simp only [q,target,show K ≠ 0 by omega,↓reduceIte]
    rw [div_le_iff₀ (by positivity),one_mul]
    exact (rate_pow hg _ _ _).ge
  have eq : (T K).val = ∅ := by
    cases K with
    | zero => omega
    | succ k => exact (step k (T k)).2 last
  refine ⟨fun i => ↑(T (i-1)).val,E,by simp [eq],b,cE,?_⟩
  intro i hi _
  cases i with
  | zero => omega
  | succ i => exact (step i (T i)).1

def highSize (n γ K w : ℕ) :=
  (2*(K:ℝ)+6*γ+11)*(n:ℝ)^((1:ℝ)+1/den γ K)*(w:ℝ)^highH γ K

theorem highBuild (h : Girth G γ) (hg : 0 < γ) (hn : 0 < card V) (hk : 1 ≤ K) (R : ℕ) :
    ∃ D : Edges V, (D.card:ℝ) ≤ highSize (card V) γ K (R+4*γ) ∧
      Nonempty (Layers G (subgraph G D) K R γ (2*γ)) := by
  let w := R+4*γ
  have hw : 0 < w := by unfold w;omega
  let a := growthRate (card V) γ K w
  obtain ⟨A,E,top,b,c,steps⟩ := sequence h hg hn hk hw
  have hi (i : ℕ) (hi : 2 ≤ i) (hj : i ≤ K) :
      (pairs G (A i) (A (i+1))).card * (R+2*γ+2*γ)^i ≤ ⌊card V*a⌋₊ := by
    rw [show R+2*γ+2*γ = w by unfold w; omega]
    simpa [weight,show i ≠ 1 by omega] using steps i (by omega) hj
  obtain ⟨D,e,T⟩ := assemble G A top γ E b _ hi
  refine ⟨D,?_,T⟩
  have g := steps 1 le_rfl hk
  simp only [weight,↓reduceIte,mul_one] at g
  have ha : 1 ≤ a := rate_ge hn γ K hw
  have hl : (card V:ℝ) ≤ card V*a := le_mul_of_one_le_right (by positivity) ha
  have hf := Nat.floor_le (show (0:ℝ) ≤ card V*a by positivity)
  have hb := (Nat.cast_le (α := ℝ)).mpr g
  have hd := (Nat.cast_le (α := ℝ)).mpr e
  push_cast at hd
  unfold highSize
  rw [mul_assoc,← rate_size]
  change (D.card:ℝ) ≤ _ * (card V*a)
  change (E.card:ℝ) ≤ _ * (card V*a) at c
  linarith only [hd,c,mul_le_mul_of_nonneg_left (hb.trans hf)
    (by positivity : (0:ℝ) ≤ 2*(2*(γ:ℝ)+1)),
    mul_le_mul_of_nonneg_left hl (by positivity : (0:ℝ) ≤ K+1),
    mul_le_mul_of_nonneg_left hf (by positivity : (0:ℝ) ≤ K+1)]
end
end Hierarchy.Upper
