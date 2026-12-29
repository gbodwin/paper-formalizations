import Spanning.Geometric

namespace Spanning.Sampling
open Finset
variable {n : ℕ} {I : Input n} {s : State (Vertex n)} {b L : ℕ}
  {a : Index (Vertex n)}

def early (I : Input n) (s : State (Vertex n)) (b L : ℕ) (a : Index (Vertex n))
    (k : ℕ) (e : Vertex n × Vertex n) (x : Vertex n) :=
  let i := Nat.log 2 (I.degree x)
  let p := accepted a (vertices s b) I.degree i
  (1-(1-p)^k) * via I s b L a e x

theorem early_bounds (ok : Ok a (vertices s b) I.degree) (large : n ≤ 2^L)
    (k : ℕ) {x : Vertex n} (hx : x ∈ vertices s b) {e : Vertex n × Vertex n} (g : e ∈ I.graph) :
    let t := via I s b L a e x
    let z := early I s b L a k e x
    0 ≤ t ∧ (1-1/(2:ℚ)^k)*t ≤ z ∧ z ≤ t := by
  dsimp only [early]
  rw [via_eq ok large hx g]
  split
  · rename_i endp
    have pos : 0 < I.degree x := by
      rw [← I.valence_eq]
      exact card_pos.mpr ⟨e,mem_filter.mpr ⟨g,endp⟩⟩
    have mem : Nat.log 2 (I.degree x) ∈ indices (vertices s b) I.degree :=
      mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,pos.ne'⟩,rfl⟩
    have h := (band_of_index mem).accept
    have m := slot_multiplier h.1 h.2 k
    have nn : (0:ℚ) ≤ 1 / (total (vertices s b) I.degree : ℚ) :=
      one_div_nonneg.mpr (Nat.cast_nonneg _)
    rw [ok.accept_eq]
    exact ⟨nn,mul_le_mul_of_nonneg_right m.1 nn,mul_le_of_le_one_left nn m.2⟩
  · simp

def raw (I : Input n) (s : State (Vertex n)) (b L : ℕ) (a : Index (Vertex n))
    (e : Vertex n × Vertex n) := ∑ x ∈ vertices s b, via I s b L a e x

def rapid (I : Input n) (s : State (Vertex n)) (b L : ℕ) (a : Index (Vertex n))
    (k : ℕ) (e : Vertex n × Vertex n) := ∑ x ∈ vertices s b, early I s b L a k e x

theorem raw_total (ok : Ok a (vertices s b) I.degree) (large : n ≤ 2^L)
    (live : (State.pool I.graph s b).Nonempty) :
    ∑ e ∈ State.pool I.graph s b, raw I s b L a e = 1 := by
  let D := total (vertices s b) I.degree
  let E := State.pool I.graph s b
  have h : D = total E (copies s b) := by
    have eq : I.degree = valence I.graph := funext fun x => (I.valence_eq x).symm
    unfold D
    rw [eq]
    exact total_eq _ (fun _ h => (I.simple _ h).ne) _ _
  have w : ∀ e ∈ E, raw I s b L a e = (copies s b e : ℚ) * (1/(D:ℚ)) := by
    intro e he
    have g := (mem_filter.mp he).1
    rw [raw,← count_ends s b e (I.simple e g).ne,Nat.cast_sum,sum_mul]
    apply sum_congr rfl
    intro x hx
    rw [via_eq ok large hx g]
    split <;> simp [D]
  have hd : E.card ≤ D := by
    rw [h]
    simpa [total] using sum_le_sum (s := E) (fun e he => (copies_valid he).1)
  have nz : (D : ℚ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le (card_pos.mpr live) hd).ne'
  rw [sum_congr rfl w,← sum_mul,← Nat.cast_sum]
  change (total E (copies s b) : ℚ) * (1/D) = 1
  rw [← h,mul_one_div,div_self nz]

theorem rapid_bounds (ok : Ok a (vertices s b) I.degree) (large : n ≤ 2^L)
    (k : ℕ) {e : Vertex n × Vertex n} (he : e ∈ State.pool I.graph s b) :
    let r := raw I s b L a e
    let z := rapid I s b L a k e
    0 ≤ r ∧ (1-1/(2:ℚ)^k)*r ≤ z ∧ z ≤ r := by
  have h := fun x (hx : x ∈ vertices s b) => early_bounds ok large k hx (mem_filter.mp he).1
  dsimp only [raw,rapid]
  rw [mul_sum]
  exact ⟨sum_nonneg (fun x hx => (h x hx).1),sum_le_sum (fun x hx => (h x hx).2.1),
    sum_le_sum (fun x hx => (h x hx).2.2)⟩

end Spanning.Sampling
