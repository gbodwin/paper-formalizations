import Certificates
import Directed
noncomputable section
set_option autoImplicit false
namespace BBW.Split
open Cycles Cycles.Directed
abbrev F := Fin 3
abbrev r := tri.r
abbrev c := tri.c
theorem cases3 (a b : F) : b = a ∨ b = r a ∨ b = r (r a) := by revert a b; decide
theorem rot (a : F) : r (r (r a)) = a := by revert a; decide
theorem inv (a : F) : c (r (r a)) = r (c a) := by revert a; decide
theorem inv' (a : F) : c (r a) = r (r (c a)) := tri.shift a
theorem diff (a : F) : r a ≠ r (r a) := tri.move _
theorem d1 (a : F) : a ≠ r a := tri.move _
theorem d2 (a : F) : a ≠ r (r a) := tri.move2 _
def offset (p q : ℕ) : ℕ → F → F → ℕ
 | 0, a, b => if b = a then 0 else if b = r a then p else 2*p
 | 1, a, b => if b = c a then 0 else if b = c (r a) then q else p
 | k+2, a, b => offset p q (k+1) (c a) b

variable {p q : ℕ}
theorem small (hp : p ≤ q) (k : ℕ) (a b : F) : offset p q (k+1) a b ≤ q := by
  induction k generalizing a with
  | zero => simp only [offset]; split_ifs <;> omega
  | succ k ih => exact ih (c a)

theorem last (p q : ℕ) (a b : F) :
    offset p q 0 a b ≤ p + offset p q 0 (r a) b ∧
    (b ≠ a → offset p q 0 a b = p + offset p q 0 (r a) b) := by
  rcases cases3 a b with e|e|e <;> subst b <;>
    simp [offset,d1,d2,Ne.symm (d1 a),Ne.symm (d2 a),Ne.symm (diff a)]
  omega

theorem pen (hp : 0 < p) (lo : p ≤ q) (hi : q ≤ 2*p) (a b : F) :
    offset p q 1 a b ≤ q + offset p q 1 (r a) b ∧
    offset p q 1 a b ≤ offset p q 0 (c a) b ∧
    (offset p q 1 a b = q + offset p q 1 (r a) b ↔ b = c (r a)) ∧
    (b ≠ c (r a) → offset p q 1 a b = offset p q 0 (c a) b) ∧
    (q = 2*p → offset p q 1 a b = offset p q 0 (c a) b) := by
  rcases cases3 (c a) b with rfl|rfl|rfl <;>
    simp [offset,inv',rot,d1,d2,Ne.symm (d1 (c a)),Ne.symm (d2 (c a)),
      Ne.symm (diff (c a))] <;> omega

variable {N : ℕ}
abbrev T (N : ℕ) := Node N 3
def W (f : ℕ → ℕ) (x y : T N) : ℝ :=
  if x.1 = y.1 then (f (N-x.1.val) : ℝ) else 1

def dist (f : ℕ → ℕ) (y x : T N) : ℕ :=
  let k := y.1.val - x.1.val
  let l := N - y.1.val
  k + offset (f l) (f (l+1)) k x.2 y.2

structure Rate (f : ℕ → ℕ) : Prop where
  pos : ∀ l, 0 < f l
  inc : ∀ i j, i < j → f i < f j
  cap : ∀ l, f (l+1) ≤ 2 * f l

def slow (l : ℕ) := l+1
def fast (l : ℕ) := 2^l
theorem slowR : Rate slow := by constructor <;> unfold slow <;> intros <;> omega
theorem fastR : Rate fast := by
  constructor
  · intro l; unfold fast; positivity
  · exact fun _ _ h => pow_lt_pow_right₀ (by decide) h
  · intro l; unfold fast; rw [pow_succ,mul_comm]

variable {f : ℕ → ℕ}
theorem positive (hf : Rate f) : Positive (@D N) (W f) := by
  intro a b _
  unfold W; split
  · exact_mod_cast hf.pos _
  · exact zero_lt_one
theorem horizontal (hf : Rate f) (l k : ℕ) (a b : F) :
    let u := offset (f l) (f (l+1)) k
    u a b ≤ f (l+k) + u (r a) b ∧
    (u a b = f (l+k) + u (r a) b ↔ (k = 0 ∧ b ≠ a) ∨ (k = 1 ∧ b = c (r a))) := by
  dsimp only
  cases k with
  | zero =>
    obtain ⟨le,eq⟩ := last (f l) (f (l+1)) a b
    refine ⟨le,?_⟩
    simp only [Nat.add_zero, zero_ne_one, false_and, or_false, true_and]
    refine ⟨fun h e => ?_, eq⟩
    subst b
    have := hf.pos l
    simp only [offset, ite_true] at h
    omega
  | succ k =>
    have hi := hf.inc l (l+1) (by omega)
    cases k with
    | zero =>
      have t := pen (hf.pos l) hi.le (hf.cap l) a b
      simpa using And.intro t.1 t.2.2.1
    | succ k =>
      have := small hi.le (k+1) a b
      have := hf.inc (l+1) (l+(k+1+1)) (by omega)
      omega

theorem vertical (hf : Rate f) (l k : ℕ) (a b : F) :
    let u := offset (f l) (f (l+1))
    u (k+1) a b ≤ u k (c a) b ∧
    (¬(k = 0 ∧ b = c (r a)) → u (k+1) a b = u k (c a) b) ∧
    (f (l+1) = 2*f l → u (k+1) a b = u k (c a) b) := by
  cases k with
  | zero =>
    have h := pen (hf.pos l) (hf.inc l (l+1) (by omega)).le (hf.cap l) a b
    exact ⟨h.2.1,fun ne => h.2.2.2.1 (fun e => ne ⟨rfl,e⟩),h.2.2.2.2⟩
  | succ k => exact ⟨le_rfl,fun _ => rfl,fun _ => rfl⟩

theorem hb (hf : Rate f) (i j : Level N) (a b : F) (le : i.val ≤ j.val) :
    let d := dist f (j,b)
    (d (i,a) : ℝ) ≤ W f (i,a) (i,r a) + d (i,r a) ∧
    ((d (i,a) : ℝ) = W f (i,a) (i,r a) + d (i,r a) ↔
      (i = j ∧ b ≠ a) ∨ (Next i j ∧ b = c (r a))) := by
  simp only [dist, W, ite_true, ← Nat.cast_add, Nat.cast_le, Nat.cast_inj]
  have u := horizontal hf (N-j.val) (j.val-i.val) a b
  dsimp only at u
  rw [show N-j.val+(j.val-i.val) = N-i.val by omega] at u
  unfold Next
  rw [show j.val-i.val = 0 ↔ i = j from by rw [Fin.ext_iff]; omega,
      show j.val-i.val = 1 ↔ j.val = i.val+1 from by omega] at u
  rw [← u.2]
  have := u.1
  omega

theorem vb (hf : Rate f) (i t j : Level N) (a b : F) (n : Next i t) (le : t.val ≤ j.val) :
    let d := dist f (j,b)
    (d (i,a) : ℝ) ≤ W f (i,a) (t,c a) + d (t,c a) ∧
    ((¬ (Next i j ∧ b = c (r a))) ∨ f (N-j.val+1) = 2 * f (N-j.val) →
      (d (i,a) : ℝ) = W f (i,a) (t,c a) + d (t,c a)) := by
  unfold Next at *
  have ne : i ≠ t := by intro e; subst t; omega
  simp only [dist, W, ne, ite_false, ← Nat.cast_one (R := ℝ), ← Nat.cast_add,
    Nat.cast_le, Nat.cast_inj]
  have u := vertical hf (N-j.val) (j.val-t.val) a b
  dsimp only at u
  rw [show j.val-i.val = j.val-t.val+1 by omega]
  have a1 := u.1
  constructor
  · omega
  rintro (h|h)
  · have := u.2.1 (fun e => h ⟨by omega,e.2⟩)
    omega
  · have := u.2.2 h
    omega
def labels (hf : Rate f) (j : Level N) (b : F) :
    Cert.Label D (W f) (j,b) (dist f (j,b)) where
  ok x := x.1.val ≤ j.val
  final := le_rfl
  zero := by simp [dist,offset]
  back := by
    rintro ⟨i,a⟩ ⟨t,z⟩ e l
    change t.val ≤ j.val at l
    change i.val ≤ j.val
    rcases e with (⟨h,_⟩|⟨h,_⟩)|⟨h,_⟩
    · change i = t at h; subst i; exact l
    · change t.val = i.val+1 at h; omega
    · contradiction
  bound := by
    rintro ⟨i,a⟩ ⟨t,z⟩ e l
    rcases e with (⟨h,g⟩|⟨h,g⟩)|⟨h,_⟩
    · change i = t at h
      change r a = z at g
      subst t z
      exact (hb hf i j a b l).1
    · change c a = z at g
      subst z
      exact (vb hf i t j a b h l).1
    · contradiction
  step := by
    rintro ⟨i,a⟩ l ne
    change i.val ≤ j.val at l
    by_cases u : (i = j ∧ b ≠ a) ∨ (Next i j ∧ b = c (r a))
    · exact ⟨(i,r a),horiz i a,l,(hb hf i j a b l).2.mpr u⟩
    have lt : i.val < j.val := by
      by_contra! h
      have eq := Fin.ext (l.antisymm h)
      exact u (Or.inl ⟨eq,fun e => ne (Prod.ext eq e.symm)⟩)
    let t : Level N := ⟨i.val+1,by omega⟩
    have le : t.val ≤ j.val := lt
    exact ⟨(t,c a),cross (S := tri) (show Next i t from rfl) a, le,
      (vb hf i t j a b rfl le).2 (Or.inl fun h => u (Or.inr h))⟩

theorem inclusion : Preserves (@D N) (W fast) (W slow) := by
  rintro _ ⟨j,b⟩ p s
  refine Cert.transfer (labels slowR j b) (labels fastR j b) (positive slowR) ?_ p s
  rintro ⟨i,a⟩ ⟨t,z⟩ e l eq
  rcases e with (⟨h,g⟩|⟨h,g⟩)|⟨h,_⟩
  · change i = t at h
    change r a = z at g
    subst t z
    exact (hb fastR i j a b l).2.mpr ((hb slowR i j a b l).2.mp eq)
  · change c a = z at g
    subst z
    exact (vb fastR i t j a b h l).2 (Or.inr (by unfold fast; rw [pow_succ,mul_comm]))
  · contradiction

theorem keep : Keeps (N := N) tri False (W fast) := by
  intro i j n a q
  have ne : i ≠ j := by intro e; subst i; unfold Next at n; omega
  have l : j.val-i.val = 1 := by unfold Next at n; omega
  apply le_trans _ (Cert.lower (labels fastR j _) q.val).2
  simp only [blue,Walk.cost,W,ne,ite_false,ite_true,add_zero,dist,l,offset,← inv' a,
    c.injective.eq_iff, Ne.symm (d1 a),fast,pow_succ,Nat.cast_add,Nat.cast_mul,
    Nat.cast_one,Nat.cast_ofNat]
  exact le_of_eq (by ring)

theorem separation (N : ℕ) :
    Fintype.card (T N) = (N+1)*3 ∧ Positive (@D N) (W fast) ∧
    Preserves (@D N) (W fast) (W slow) ∧ Aspect (@D N) (W slow) ((N:ℝ)+1) ∧
    ∀ w : Weight (T N), Positive D w → Preserves D w (W fast) →
      ∃ z, Aspect D w z ∧ (2:ℝ)^N ≤ z := by
  refine ⟨by simp [T,Node,Level],positive fastR,inclusion,?_,?_⟩
  · refine ⟨positive slowR,1,(N:ℝ)+1,⟨⟨_,_,horiz (S := tri) (Fin.last N) 0,?_⟩,?_⟩,
      ⟨⟨_,_,horiz (S := tri) (0 : Level N) 0,?_⟩,?_⟩,by simp⟩
    · simp [W,slow]
    · intro x y _; simp [W,slow]; split <;> simp
    · simp [W,slow]
    · intro x y _; unfold W; split
      · unfold slow; exact_mod_cast Nat.add_le_add_right (Nat.sub_le _ _) 1
      · simp
  intro w pos h
  obtain ⟨z,ar⟩ := aspect_exists ⟨_,_,horiz (S := tri) 0 0⟩ pos
  exact ⟨z,ar,lemma22 (fun _ _ n a => h _ (keep n a)) ar⟩
end BBW.Split
