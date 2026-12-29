import Spanning.Layer

/-! Printed pp. 10–11. Generate the next layer with the residual graph as
a logical mask. A YES answer in any earlier layer excludes the sampled edge.
The original pool, including all deleted edges, is used at every layer. -/
namespace Spanning.State
open Finset
variable {V A : Type} [DecidableEq V] [Fintype V]
  {G H : Graph V} {t L M R j k : ℕ}

def cascade (G : Graph V) (L R j : ℕ) :
    ℕ → ℕ → Graph V → (List (RunState V) → Dice A) → Dice A
| 0, _, _, next => next []
| k+1, t, H, next =>
  layer G H L ((t+1)*R) j
    (fun z => cascade G L R j k (t+1) (H \ output H z.cur)
      (fun zs => next (z::zs))) (Fintype.card V+L) initial

def experiment (G : Graph V) (L R j k : ℕ) : Dice (List (RunState V)) :=
  cascade G L R j k 0 G Dice.done

inductive Excellent (L M : ℕ) : Graph V → ℕ → List (RunState V) → Prop
| nil (H : Graph V) : Excellent L M H 0 []
| cons {H : Graph V} {z : RunState V} {k : ℕ} {zs : List (RunState V)} :
    Built H z.cur → meets H L M z →
    Excellent L M (H \ output H z.cur) k zs → Excellent L M H (k+1) (z::zs)

theorem completed {fuel : ℕ} {z : RunState V} (p : Parameters V L M R)
    (v : Valid H M L fuel z) (eq : z.b = L) : meets H L M z := by
  have past : Past H z.cur L M z.exit := by
    have h := v.past
    rw [eq] at h
    exact h
  exact ⟨eq,past,lemma_2_4 v.built,size_at_exits v.built p.large z.exit
    (fun i hi => (past i hi).1) (fun i hi => (past i hi).2)⟩

theorem cascade_bound (p : Parameters V L M R) (j : ℕ) (h : Residual G H t)
    (P : A → Prop) [DecidablePred P] (next : List (RunState V) → Dice A)
    (finish : ∀ zs, Excellent L M H k zs → Dice.prob P (next zs) = 0) :
    Dice.prob P (cascade G L R j k t H next) * ((2^j : ℕ) : ℚ) ≤
      ((k*(Fintype.card V+L) : ℕ) : ℚ) := by
  induction k generalizing t H next with
  | zero => simp [cascade,finish [] (.nil H)]
  | succ k ih =>
    rw [cascade,Nat.succ_mul k]
    apply layer_bound p j h P _ _ _ (valid_initial H L M)
    intro u v eq
    have good := completed p v eq
    have size : (output H u.2.cur).card ≤ 2*Fintype.card V := by
      have := good.2.2.2
      have := p.small
      omega
    apply ih (h.inc _ size)
    exact fun zs tail => finish _ (.cons v.built good tail)

open Classical in
theorem all_stages (p : Parameters V L M R) (G : Graph V) (j k : ℕ) :
    Dice.prob (fun zs => ¬ Excellent L M G k zs) (experiment G L R j k) *
      ((2^j : ℕ) : ℚ) ≤ ((k*(Fintype.card V+L) : ℕ) : ℚ) := by
  apply cascade_bound p j (show Residual G G 0 from ⟨Subset.rfl,by simp⟩)
  intro zs ok
  simp [Dice.prob,ok]

theorem Excellent.or_certificate {zs : List (RunState V)} (a : Excellent L M H k zs) :
    Runs H (zs.map RunState.cur) ∧ zs.length = k ∧
    Certificate H (answers H (zs.map RunState.cur)) k ∧
    (answers H (zs.map RunState.cur)).card ≤ k*(Fintype.card V-1+L*M) := by
  induction a with
  | nil H =>
    have w := lemma_2_8_or (Runs.nil H)
    exact ⟨.nil H,rfl,w,by simp [answers]⟩
  | @cons H z k zs b ok _ ih =>
    have run : Runs H ((z::zs).map RunState.cur) := .cons b ih.1
    have len : (z::zs).length = k+1 := by simp [ih.2.1]
    have cert := lemma_2_8_or run
    rw [List.length_map,len] at cert
    refine ⟨run,len,cert,?_⟩
    rw [List.map_cons,or_step,Nat.succ_mul,Nat.add_comm (k*_)]
    exact (card_union_le _ _).trans (Nat.add_le_add ok.2.2.2 ih.2.2.2)

end Spanning.State
