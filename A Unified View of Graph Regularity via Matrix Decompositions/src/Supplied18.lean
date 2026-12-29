import Pad18
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Pad
variable {V : Type} [Fintype V]

def eps (q : ℕ) : ℝ := 1 / (4096 * ((q:ℝ)+1))
def edges (q m : ℕ) : ℝ := ((q:ℝ)+1)*m

theorem calibrated (q m : ℕ) :
    0 < eps q ∧ eps q ≤ 1 ∧ eps q * edges q m = m / 4096 := by
  unfold eps edges
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_,?_⟩
  · linarith only [Nat.cast_nonneg (α := ℝ) q]
  · field_simp

theorem residual {A : Mat V} {m : ℕ} (h : Simple A) (hm : total A = 2*m) (q : ℕ) :
    let G := pad A 1 (q*m)
    let B : Mat (X V 1 (q*m)) := full (fun _ => 1) H
    (∀ C, |rect (G-B) C| ≤ 8192 * eps q * edges q m) ∧
    |rect (G-B) (fun _ => true,fun _ => true)| = 8192 * eps q * edges q m := by
  have e : pad A 1 (q*m) - full (fun _ => 1) H = old A := by
    ext p
    simp [full,pad]
  dsimp only
  rw [e,mul_assoc, (calibrated q m).2.2]
  constructor
  · intro C
    rw [old_rect]
    obtain ⟨lo,hi⟩ := bounds h (C.1 ∘ inj 1 (q*m),C.2 ∘ inj 1 (q*m))
    rw [abs_of_nonneg lo]
    linarith only [hi,hm]
  · rw [old_rect]
    unfold total at hm
    simp [rect,inside,hm]
    ring

theorem supplied {A : Mat V} {m : ℕ} (h : Simple A) (hm : total A = 2*m) (q : ℕ) :
    let G := pad A 1 (q*m)
    let B := (H : Mat (X V 1 (q*m)))
    Simple G ∧ total G = 2 * edges q m ∧ Simple B ∧
    B = term (L,R) + term (R,L) ∧
    total (term (L,R) : Mat (X V 1 (q*m))) ≤ edges q m ∧
    total (term (R,L) : Mat (X V 1 (q*m))) ≤ edges q m ∧
    (∀ C, |rect (G-full (fun _ => 1) B) C| ≤ 8192 * eps q * edges q m) ∧
    ∀ (bisect : Bool) S, near G bisect (eps q * edges q m) S →
      near A false (m / 4096) (S ∘ inj 1 (q*m)) := by
  refine ⟨simple h _ _,?_,simpleH,rfl,?_,?_,(residual h hm q).1,?_⟩
  · rw [total_all,hm,edges]
    push_cast
    ring
  · rw [total_terms.1,edges]
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) m]
  · rw [total_terms.2,edges]
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) m]
  · intro b S hs
    rw [← (calibrated q m).2.2]
    exact restrict hs

end GraphRegularity.Pad

namespace GraphRegularity.Dynamic
variable {V : Type} [Fintype V] [Nonempty V] {r : ℕ}

def grid (r n : ℕ) (K ε : ℝ) := 1 + ⌈4 * (r:ℝ) * Nat.clog 2 n * K / ε⌉₊

theorem supplied_target (A : Mat V) {d : V → ℝ} (hd : ∀ i, 0 < d i)
    (C : Fin r → Cut V) (c : Fin r → ℝ) (H : Mat V) {ε K m : ℝ}
    (hε : 0 < ε) (hk : 0 ≤ K) (hm : 0 ≤ m)
    (he : ∀ p, H p = ∑ i, if inside (C i) p then c i else 0)
    (hc : ∀ i, |c i| * (part d C univ (i,true) * part d C univ (i,false)) ≤ K * m)
    (ha : ∀ S, |rect (A - full d H) S| ≤ ε*m/4) :
    let n := Fintype.card V
    let D := grid r n K ε
    ∃ t : Tree V, Valid t ∧ nodes t = univ ∧ height t ≤ Nat.clog 2 n ∧
    (∀ u : Tree V, (candidates D u d C).card ≤ (n+1) * (D+1)^(2*r)) ∧
    ∀ (ok : ℕ → Prop) (maximise : Bool) (S : Finset V), ok S.card →
      let T := bestSide A (candidates D t d C) ok maximise
      ok T.card ∧ signed maximise (score A S) ≤ signed maximise (score A T) + ε*m := by
  intro n D
  obtain ⟨t,hu,hv,hh⟩ := balanced (V := V)
  refine ⟨t,hv,hu,hh,fun u => candidates_size D u d C,?_⟩
  have hD : 0 < D := by unfold D grid; omega
  have i : 4 * (r:ℝ) * Nat.clog 2 n * K ≤ D * ε := by
    apply (div_le_iff₀ hε).mp
    exact (Nat.le_ceil _).trans (by unfold D grid; push_cast; linarith)
  have j : 4 * (r:ℝ) * height t * K ≤ D * ε :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show (height t:ℝ) ≤ Nat.clog 2 n by exact_mod_cast hh) (by positivity)) hk).trans i
  have p : 2 * r * (height t:ℝ) * (K*m) ≤ D * (ε*m/2) := by
    linarith only [mul_le_mul_of_nonneg_right j hm]
  intro ok b S hs
  have ans := optimize A hd t hv hu C c H he hD p hc ha ok b S hs
  rwa [show 2 * (ε*m/4) + ε*m/2 = ε*m by ring] at ans

end GraphRegularity.Dynamic
