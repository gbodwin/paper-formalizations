import Weak.Rounding
import Weak.Run
namespace Directed.LDD
open Finset Fair Maker
variable {E : Type} [DecidableEq E]

def ticket (xs : List (Finset E)) := (build (fun _ => 1) ∅ xs).2

omit [DecidableEq E] in
theorem onesList (xs : List (Finset E)) :
    (build (fun _ => 1) ∅ xs).1 = (xs.length:ℚ) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [build,ih,List.length_cons,Nat.cast_add,Nat.cast_one]; ring

omit [DecidableEq E] in
theorem tickets (xs : List (Finset E)) :
    (ticket xs).ok ∧ (ticket xs).depth ≤ xs.length ∧
      ∀ f : Finset E → ℝ, (xs.length:ℝ)*(ticket xs).val f = (xs.map f).sum := by
  obtain ⟨_,h,d,t⟩ := build_spec (fun _ => 1) ∅ (fun _ => zero_le_one) xs
  exact ⟨h,d,fun f => by simpa [ticket,onesList] using t f⟩

def mark (e : E) (X : Finset E) : ℝ := if e ∈ X then 1 else 0

theorem rate (xs : List (Finset E)) (h : 0 < xs.length) (e : E) :
    (ticket xs).val (mark e) = (hits e xs:ℝ)/xs.length := by
  rw [eq_div_iff (by positivity),mul_comm,(tickets xs).2.2]
  clear h
  induction xs with
  | nil => simp [hits]
  | cons X xs ih =>
    by_cases a : e ∈ X <;> simp [hits,a,ih,show mark e X = (if e ∈ X then 1 else 0) from rfl,add_comm]

theorem every (xs : List (Finset E)) (h : 0 < xs.length) (t : List Bool)
    (X : Finset E) (a : Code.read t (ticket xs) = .emit X) : X ∈ xs := by
  let f : Finset E → ℝ := fun Y => if Y ∈ xs then 0 else 1
  have hf (Y) : 0 ≤ f Y ∧ f Y ≤ 1 := by unfold f; split <;> norm_num
  have z := (tickets xs).2.2 f
  have k : (xs.map f).sum = 0 := by
    apply List.sum_eq_zero
    intro y hy
    obtain ⟨Y,hm,rfl⟩ := List.mem_map.mp hy
    simp [f,hm]
  have v := reachable hf t (tickets xs).1
    ((mul_eq_zero.mp (z.trans k)).resolve_left (by positivity))
  rw [a,Code.val] at v
  by_contra no
  simp [f,no] at v

def Delivers (A : Finset E → Prop) (b : E → ℚ) (n : ℕ) (xs : List (Finset E)) :=
  xs.length = n ∧ (∀ X ∈ xs, A X) ∧
  (∀ e, (hits e xs:ℚ)/n ≤ b e) ∧
  (∀ t X, Code.read t (ticket xs) = .emit X → A X) ∧
  Work (ticket xs) n ∧
  ∀ e, (ticket xs).val (mark e) ≤ b e ∧
    ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ l ≥ k,
      (ticket xs).seen l (mark e) ≤ (ticket xs).val (mark e) ∧
      (ticket xs).val (mark e) < (ticket xs).seen l (mark e) + ε

theorem deliver {A : Finset E → Prop} {b : E → ℚ} {n : ℕ} {xs : List (Finset E)}
    (hn : 0 < n) (len : xs.length = n) (valid : ∀ X ∈ xs, A X)
    (freq : ∀ e, (hits e xs:ℚ)/n ≤ b e) : Delivers A b n xs := by
  subst n
  obtain ⟨ok,d,_⟩ := tickets xs
  refine ⟨rfl,valid,freq,fun t X a => valid X (every xs hn t X a),
    ⟨fun i => (Code.expectation i _).trans (by gcongr),
    fun i => (Code.tail_bound i _).trans (by gcongr),
    fun _ h => Code.almost_sure _ h⟩,fun e => ⟨?_,fun _ h => Code.limit ok ?_ h⟩⟩
  · rw [rate xs hn]
    simpa only [Rat.cast_div,Rat.cast_natCast] using (Rat.cast_le (K:=ℝ)).mpr (freq e)
  intro X
  unfold mark
  split <;> norm_num
end Directed.LDD
