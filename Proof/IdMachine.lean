import IdQuery
namespace LightEFTSpanners.NativeWeighted.Layers.Rows
open Finset Raw Raw.Binary CorrectedRuntime
open scoped NNReal
variable {n m q b : ℕ}
variable {d : Rows n m} {G : Graph (Fin n) (Fin m)} {w : Fin m → ℝ≥0}
variable {A H : Ids m} {T : Fin (q+1) → Ids m} {es : List (Fin m)} {t : ℝ≥0} {r : ℚ}

def action (d : Rows n m) (r : ℚ) (b : ℕ) (es : List (Fin m))
    (T : Fin (q+1) → Ids m) (i : Fin (q+1)) (B : Ids m) :=
  (d.pass r b (T i) (remaining es B)).1

def loop (d : Rows n m) (r : ℚ) (b : ℕ) (es : List (Fin m)) (H : Ids m)
    (T : Fin (q+1) → Ids m) : ℕ → Ids m × ℕ :=
  Nat.rec (H,0) (fun i z =>
    if h : i < q+1 then
      let a := d.pass r b (T ⟨i,h⟩) (remaining es z.1)
      (z.1 ∪ a.1,z.2+a.2)
    else z)

theorem step_ok (hd : Represents d G w A b) (ho : Order w A es) (hc : Cover G A H q T)
    (hr : Fits b r) (ht : (r:ℝ) = (t:ℝ)) :
    CorrectStep G w t T es (d.action r b es T) := by
  intro i B
  have he := (pass_spec hd ((hc.subset i).trans hc.seed) hr ht (remaining es B)
    (fun e h => (ho.mem _).mp (List.mem_filter.mp h).1)).1
  unfold action
  rw [he]
  congr 1 <;> first | exact Subsingleton.elim _ _ | (congr 1; exact Subsingleton.elim _ _)

theorem loop_spec (hd : Represents d G w A b) (ho : Order w A es) (hc : Cover G A H q T)
    (hr : Fits b r) (ht : (r:ℝ) = (t:ℝ)) (i : ℕ) (hi : i ≤ q+1) :
    (d.loop r b es H T i).1 = run H (d.action r b es T) i ∧
    (d.loop r b es H T i).2 ≤ i*(es.length*((distanceBudget n+1)*arithmeticFee (width n b))) := by
  induction i with
  | zero => simp [loop,run]
  | succ i ih =>
    have hi' : i < q+1 := hi
    obtain ⟨hx,hy⟩ := ih hi'.le
    let D := (d.loop r b es H T i).1
    let j : Fin (q+1) := ⟨i,hi'⟩
    have hz := (pass_spec hd ((hc.subset j).trans hc.seed) hr ht (remaining es D)
      (fun e h => (ho.mem _).mp (List.mem_filter.mp h).1)).2
    have hlen : (remaining es D).length ≤ es.length := List.length_filter_le _ _
    have hloop : d.loop r b es H T (i+1) =
        (D ∪ (d.pass r b (T j) (remaining es D)).1,
          (d.loop r b es H T i).2 + (d.pass r b (T j) (remaining es D)).2) := by
      simp only [loop,dite_eq_left hi',D,j]
    rw [hloop]
    constructor
    · dsimp only [D]
      rw [hx,run_succ,dite_eq_left hi']
      rfl
    · rw [Nat.succ_mul]
      exact add_le_add hy (hz.trans (Nat.mul_le_mul_right _ hlen))

theorem execute (hd : Represents d G w A b) (ho : Order w A es) (hc : Cover G A H q T)
    (hr : Fits b r) (ht : (r:ℝ) = (t:ℝ)) (ht' : 1 < t) {f : ℕ} (hf : 2*f ≤ q)
    (hw : (totalWeight w H:ℝ) ≤ 6*(minimumPreserverWeight G w A q : ℝ)) :
    let z := d.loop r b es H T (q+1)
    IsEFTSpanner G w A z.1 f t ∧
    (totalWeight w z.1 : ℝ) ≤
      (1+2*extremalLightness n ((t+1:ℝ≥0):ℝ))*6*(minimumPreserverWeight G w A q : ℝ) ∧
    z.2 ≤ (q+1)*(es.length*((distanceBudget n+1)*arithmeticFee (width n b))) := by
  obtain ⟨he,hc'⟩ := loop_spec hd ho hc hr ht (q+1) le_rfl
  obtain ⟨hs,hl⟩ := guarantee hf ht' hc ho (step_ok hd ho hc hr ht) hw
  rw [Fintype.card_fin] at hl
  dsimp only
  rw [he]
  have heq : (fun a b : Fin m => Classical.propDecidable (a = b)) = (inferInstance : DecidableEq (Fin m)) := Subsingleton.elim _ _
  rw [heq] at hs hl
  exact ⟨hs,hl,hc'⟩
end LightEFTSpanners.NativeWeighted.Layers.Rows
