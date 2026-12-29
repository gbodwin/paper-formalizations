import Cells
namespace LightEFTSpanners.NativeWeighted.Layers.Tariff
open Finset Raw Raw.Binary CorrectedRuntime
open scoped NNReal
variable {n m q b N : ℕ}

def stepId (d : Rows n m) (r : ℚ) (b : ℕ) (e : Fin m) (y : Ids m × ℕ) :=
  let M := table d y.1
  let W := width n b
  let p := times W (encode r) (encode (d.cost e))
  let a := short W M.1 (d.x e) (d.y e) p.1
  ((if e ∈ y.1 ∨ a.1 = true then y.1 else insert e y.1,
     y.2+(a.2+charged W p.2)),M.2+8)

def pass (d : Rows n m) (r : ℚ) (b : ℕ) (S : Ids m) :=
  sweep (stepId d r b) (S,0)

theorem pass_spec (d : Rows n m) (r : ℚ) (b : ℕ) (S : Ids m) (es : List (Fin m))
    {z : ℕ} (hn : n+1 ≤ z) (hm : m+1 ≤ z) :
    (pass d r b S es).1 = d.pass r b S es ∧
    (pass d r b S es).2 ≤ es.length*(64*z^4) := by
  have h := sweep_spec (stepId d r b) (S,0) (64*z^4)
    (fun _ y => table_bound d y.1 hn hm) es
  refine ⟨h.1.trans ?_,h.2⟩
  clear h
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldr_cons,ih,Rows.pass_cons]
    simp only [stepId,(table_spec d _).1,Rows.testId]
    rfl

def loop (d : Rows n m) (r : ℚ) (b : ℕ) (es : List (Fin m)) (H : Ids m)
    (T : Fin (q+1) → Ids m) : ℕ → (Ids m × ℕ) × ℕ :=
  Nat.rec ((H,0),0) fun i y =>
    if h : i < q+1 then
      let a := pass d r b (T ⟨i,h⟩) (remaining es y.1.1)
      ((y.1.1 ∪ a.1.1,y.1.2+a.1.2),y.2+(a.2+8*(m+es.length+1)))
    else y

theorem loop_spec (d : Rows n m) (r : ℚ) (b : ℕ) (es : List (Fin m)) (H : Ids m)
    (T : Fin (q+1) → Ids m) {z : ℕ} (hn : n+1 ≤ z) (hm : m+1 ≤ z)
    (hl : es.length ≤ m) (i : ℕ) (hi : i ≤ q+1) :
    (loop d r b es H T i).1 = d.loop r b es H T i ∧
    (loop d r b es H T i).2 ≤ i*(m+1)*(64*z^4) := by
  induction i with
  | zero => simp [loop,Rows.loop]
  | succ i ih =>
    have hi' : i < q+1 := hi
    obtain ⟨hy,hw⟩ := ih hi'.le
    let xs := remaining es (d.loop r b es H T i).1
    obtain ⟨hp,hc⟩ := pass_spec d r b (T ⟨i,hi'⟩) xs hn hm
    have hx : xs.length ≤ m := (List.length_filter_le _ _).trans hl
    have h₀ := power hm (by omega) 4 (by decide)
    have h₁ : 8*(m+es.length+1) ≤ 64*z^4 := by omega
    have h₂ := hc.trans (Nat.mul_le_mul_right (64*z^4) hx)
    simp only [loop,Rows.loop] at hy hw ⊢
    simp only [dite_eq_left hi',hy]
    refine ⟨?_,?_⟩
    · unfold xs Rows.loop at hp
      rw [hp]
    · rw [show (i+1)*(m+1)*(64*z^4) = i*(m+1)*(64*z^4)+(m*(64*z^4)+64*z^4) by ring]
      exact add_le_add hw (add_le_add h₂ h₁)

end LightEFTSpanners.NativeWeighted.Layers.Tariff
