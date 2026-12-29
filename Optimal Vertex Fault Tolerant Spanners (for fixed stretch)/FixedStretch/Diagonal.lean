import FixedStretch.Rectangles

namespace FixedStretch.Rectangle
open Finset SimpleGraph Grouping
open scoped ENNReal
attribute [local instance] Classical.propDecidable

/-- A common decoder for the entire graph space. -/
theorem global (X : Type) [Fintype X] [DecidableEq X] (r f d : ℕ) (hr : 0 < r)
    (hd : 2*(ratio r)^2 ≤ scale r-d) :
    Compress (⊤ : SimpleGraph X) 3 f
      (budget (Fintype.card X) f r d (Fintype.card X) (Fintype.card X)) := by
  obtain ⟨c,hc⟩ := rectangles r f d hr hd (univ : Finset X) univ
  simp only [card_univ] at c hc
  let n := Fintype.card X
  let b := budget n f r d n n
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (2^b)) ≤ Fintype.card (Fin b → Bool) by simp)
  let write := fun H => List.ofFn (g (c H))
  have ok : ∃ read : Decoder X, ∀ H ≤ (⊤ : SimpleGraph X), ∀ a z D, Legal H .edge f D →
      dist H unitW D a z ≤ read (write H) a z D ∧
      read (write H) a z D ≤ ((3:ℕ) : ℝ≥0∞)*dist H unitW D a z := by
    apply (decoder_iff 3 f write).mpr
    intro H _ K _ eq a z D hd' _
    have h := hc H K (g.injective (List.ofFn_injective eq)) D hd'
    have h' := comparison (H := H.deleteEdges D.links) (K := K.deleteEdges D.links)
      (fun {x y} => h x (mem_univ _) y (mem_univ _)) a z
    unfold dist
    rw [hd'.1]
    simpa using h'
  obtain ⟨read,hread⟩ := ok
  exact ⟨write,read,fun _ => by simp [write,b,n],hread⟩

def available (f n b : ℕ) : Prop :=
  ∃ r d : ℕ, 0 < r ∧ 2*(ratio r)^2 ≤ scale r-d ∧ b = budget n f r d n n

theorem possible (f n : ℕ) : ∃ b, available f n b :=
  ⟨_,2,0,by decide,by simp [scale],rfl⟩

open Classical in
noncomputable def bits (f n : ℕ) := Nat.find (possible f n)

theorem fits (f : ℕ) : Fits .edge 3 f (bits f) := by
  intro X _ _
  have h : available f (Fintype.card X) (bits f (Fintype.card X)) := by
    classical
    exact Nat.find_spec (possible f _)
  obtain ⟨r,d,hr,hd,he⟩ := h
  obtain ⟨enc,read,hlen,hread⟩ := global X r f d hr hd
  exact ⟨enc,read,fun H => (by rw [he,hlen]),fun H => hread H le_top⟩

theorem subquadratic (P R : ℕ) (hR : 0 < R) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ f ≤ P*n, R * bits f n < n^2 := by
  classical
  let r := 4*R
  have hr : 0 < r := by unfold r; omega
  let d := scale r-2*(ratio r)^2
  have hd : scale r-d = 2*(ratio r)^2 := by
    have hs : 2*(ratio r)^2 ≤ scale r :=
      Nat.mul_le_mul_right _ (show 2 ≤ r by unfold r; omega)
    unfold d
    omega
  obtain ⟨N,hN⟩ := tiny (2*R * 3^d * (8+2*P)) 1
  refine ⟨N,?_⟩
  intro n hn f hf
  obtain ⟨hp,ht⟩ := hN _ hn
  rw [pow_one] at ht
  have hw : 1 ≤ width n := by unfold width; omega
  have htax : tax n f ≤ (8+2*P)*width n*n := by
    unfold tax
    have h₁ := Nat.mul_le_mul_left n hw
    have h₂ := Nat.mul_le_mul_right (width n) hf
    nlinarith
  have ho : 2*R * (3^d * tax n f) < n^2 := by
    calc
      _ ≤ 2*R * (3^d * ((8+2*P)*width n*n)) := by gcongr
      _ = 2*R * 3^d * (8+2*P) * width n*n := by ring
      _ < n^2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right ht hp
  have hm : 2*R * ((scale r-d)*(n*n)/scale r) ≤ n^2 := by
    rw [hd]
    apply le_of_mul_le_mul_right _ (scale_pos hr)
    rw [mul_assoc]
    refine (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)).trans_eq ?_
    unfold scale r
    ring
  have hl : bits f n ≤ budget n f r d n n :=
    Nat.find_min' (possible f n) ⟨r,d,hr,hd.ge,rfl⟩
  refine lt_of_le_of_lt (Nat.mul_le_mul_left R hl) ?_
  unfold budget
  rw [mul_add]
  rw [mul_assoc 2 R] at ho hm
  omega

/-- At stretch three this defeats a lower bound required simultaneously for
every sufficiently large size and every fault budget in the proportional range. -/
theorem diagonal (P C : ℕ) (hp : 0 < P) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ f ≤ P*n, n ≤ P*f → C*(bits f n)^2 < f*n^3 := by
  obtain ⟨N,hN⟩ := subquadratic P (P*C+1) (by omega)
  refine ⟨N,?_⟩
  intro n hn f hf h
  apply lt_of_mul_lt_mul_left _ hp.le
  calc
    _ = P*C*(bits f n)^2 := by ring
    _ ≤ ((P*C+1)*bits f n)^2 := by
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ (by nlinarith)
    _ < (n^2)^2 := Nat.pow_lt_pow_left (hN n hn f hf) (by decide)
    _ = n*n^3 := by ring
    _ ≤ P*(f*n^3) := by rw [← mul_assoc]; gcongr

/-- Arbitrarily widely separated sizes and budgets. Taking C=P=i+1 and
M=i gives a sequence with f tending to infinity and f/n tending to zero. -/
theorem separated (P C M : ℕ) (hp : 0 < P) :
    ∃ f ≥ M, 0 < f ∧ C*(bits f (P*f))^2 < f*(P*f)^3 := by
  obtain ⟨N,hN⟩ := diagonal P C hp
  let f := M+N+1
  have h : f ≤ P*f := Nat.le_mul_of_pos_left _ hp
  exact ⟨f,by unfold f; omega,by unfold f; omega,
    hN (P*f) (le_trans (by unfold f; omega : N ≤ f) h) f
      (h.trans (Nat.le_mul_of_pos_left _ hp)) le_rfl⟩

end FixedStretch.Rectangle
