import PairEight.Receipts
open Finset
namespace WA.Exec.Nine
variable {V : Type} [LinearOrder V] [Fintype V] {N : Network V} {P : Finset (V × V)}
  {q : ℕ} {H : Ed V} {rs : List (Finset V)} {o : Accepted V}
local notation "n" => Fintype.card V

theorem batch_receipt (e : batch N P q H rs = some o) :
    o.selected = (rs.take o.used).filter (fun R => #(trial N P q R) ≤ 98*(17*n*q)) ∧
    ∀ f, f ∈ o.graph ↔ f ∈ H ∨ ∃ R ∈ o.selected, f ∈ trial N P q R := by
  induction rs generalizing H o with
  | nil => simp [batch] at e
  | cons R rs ih =>
    rw [batch] at e
    split at e
    · rename_i h
      cases e
      simp [next,h.1]
    obtain ⟨a,ha,eq⟩ := Option.map_eq_some_iff.mp e
    subst o
    obtain ⟨sel,mem⟩ := ih ha
    by_cases le : #(trial N P q R) ≤ 98*(17*n*q)
    · simp [List.take_succ_cons,le,mem,next,sel,or_assoc]
    simp [List.take_succ_cons,le,mem,next,sel]

theorem phase_receipt (N : Network V) (P : Finset (V × V)) (bs : Batches V) (f : Sym2 V) :
    let o := phase N P bs
    f ∈ o.graph ↔ ∃ R ∈ o.selected, f ∈ trial N P (fourth #P) R := by
  unfold phase
  dsimp only
  split
  · simp [fallback]
  rename_i a h
  obtain ⟨_,_,_,_,_,e⟩ := first h
  simpa using (batch_receipt e).2 f

theorem Legal.cores {C : Tape V} {ss : List (Stage V)}
    (h : Legal N P C ss) (s : Stage V) (hs : s ∈ ss) :
    (∀ f, f ∈ s.result.graph ↔ ∃ R ∈ s.result.selected, f ∈ trial N s.pending (fourth #s.pending) R) ∧
    ∀ R ∈ s.result.selected, let a := Exec.solve N R
      Exec.Legal N R (initial N (degree #R)) a.graph a.purchases ∧
      History N.real R (initial N (degree #R)) a.graph a.purchases.length ∧
      a.graph ⊆ s.result.graph ∧ a.graph ⊆ join ss := by
  have eq : ∀ f, f ∈ s.result.graph ↔
      ∃ R ∈ s.result.selected, f ∈ trial N s.pending (fourth #s.pending) R := by
    induction h with
    | done => simp at hs
    | @more P C a T rest pos eq _ _ _ _ ih =>
      rcases List.mem_cons.mp hs with rfl|m
      · subst a; exact phase_receipt _ _ _
      exact ih m
  refine ⟨eq,?_⟩
  intro R hr
  have sub : (Exec.solve N R).graph ⊆ s.result.graph :=
    fun f hf => (eq f).mpr ⟨R,hr,mem_union_right _ hf⟩
  obtain ⟨_,trace,hist,_⟩ := Exec.solve_spec N R
  exact ⟨trace,hist,sub,sub.trans (h.retained s hs).2⟩

end WA.Exec.Nine
