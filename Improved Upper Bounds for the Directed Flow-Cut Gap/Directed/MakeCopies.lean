import Directed.MakeTree
namespace Directed.Maker
open Adaptive Fair Finset
variable {X : Type} {c : Code X} {p : Law X} {d : ℕ}

def copies (c : Code X) : ℕ → Code (List X)
  | 0 => .emit []
  | k+1 =>
    let suffix := copies c k
    c.bind fun x => suffix.bind (fun xs => .emit (x::xs))

theorem Matches.copies_spec (e : Matches c p d) (k : ℕ) :
    Matches (copies c k) (p.runs k) (k*d) := by
  induction k with
  | zero =>
    refine ⟨trivial,Nat.zero_le _,fun f => ?_⟩
    rw [Law.runs,Law.pure_mean]; rfl
  | succ k ih =>
    rw [copies,Law.runs]
    constructor
    · exact c.bind_ok _ e.ok (fun _ => Code.bind_ok _ _ ih.ok (fun _ => trivial))
    · refine (c.bind_depth _ (d:=k*d) ?_).trans (by rw [Nat.succ_mul,add_comm]; exact Nat.add_le_add_left e.depth _)
      intro x
      exact (Code.bind_depth _ _ (d:=0) (fun _ => le_rfl)).trans (by simpa using ih.depth)
    · intro f
      rw [Code.bind_val,e.same,Law.chain,Law.mean]
      apply sum_congr rfl
      intro i _
      rw [Code.bind_val,ih.same,Law.chain]
      simp only [Law.pure_mean,Code.val]
      rfl

theorem reachable {f : X → ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (t : List Bool) (h : c.ok) (e : c.val f = 0) : (Code.read t c).val f = 0 := by
  induction t generalizing c with
  | nil => exact e
  | cons b t ih =>
    apply ih (Code.step_ok h b)
    have eq := Code.conserve c f
    have l := (Code.range_val (Code.step_ok h false) hf).1
    have r := (Code.range_val (Code.step_ok h true) hf).1
    cases b <;> linarith only [eq,e,l,r]

theorem Matches.sound (e : Matches c p d) (P : X → Prop) (hp : ∀ i, P (p.out i))
    (t : List Bool) (x : X) (h : Code.read t c = .emit x) : P x := by
  classical
  let f := fun x => if P x then (0:ℝ) else 1
  have hf (x) : 0 ≤ f x ∧ f x ≤ 1 := by unfold f; split <;> norm_num
  have hz : c.val f = 0 := by rw [e.same]; simp [Law.mean,f,hp]
  have hx := reachable hf t e.ok hz
  rw [h,Code.val] at hx
  by_contra no
  simp [f,no] at hx

theorem Matches.work (e : Matches c p d) : Work c d := by
  exact ⟨fun b => (Code.expectation b c).trans (by gcongr; exact e.depth),
    fun b => (Code.tail_bound b c).trans (by gcongr; exact e.depth),
    fun _ h => Code.almost_sure c h⟩

theorem Matches.exact (e : Matches c p d) : Fair.Exact p c := by
  classical
  refine ⟨e.same,?_⟩
  intro A ε pos
  have hA (x : X) : 0 ≤ (if A x then (1:ℝ) else 0) ∧
      (if A x then (1:ℝ) else 0) ≤ 1 := by split <;> norm_num
  simpa only [e.same,Law.prob] using Code.limit e.ok hA pos
end Directed.Maker
