import Spanning.Oracle


/-! Printed pp. 11–13. Deterministic analysis after fixing the entire
random tape. The trace includes both the requested vertex and a possible
answer vertex for a list access. No exchangeability of a trace is assumed. -/
namespace Spanning
open Finset
variable {n : ℕ} {A : Type} {t : ℕ}

def Probe.touches (I : Input n) : Probe n → Finset (Vertex n)
| degree x => {x}
| matrix x y => {x,y}
| entry x j => match I.entry x j with
    | none => {x}
    | some y => {x,y}

theorem Probe.two (p : Probe n) (I : Input n) : (p.touches I).card ≤ 2 := by
  have pair (x y : Vertex n) : (Finset.card ({x,y} : Finset (Vertex n))) ≤ 2 :=
    (card_insert_le _ _).trans (by simp)
  cases p with
  | degree => simp [touches]
  | matrix => exact pair _ _
  | entry x j =>
    rw [touches]
    split
    · simp
    · exact pair _ _

namespace Tree

def trace (I : Input n) : {t : ℕ} → Tree n A t → List (Probe n × ℕ)
| _, .done _ => []
| _, .call p next => (p,I.reply p) :: trace I (next (I.reply p))

theorem trace_len (T : Tree n A t) (I : Input n) : (T.trace I).length = (T.run I).2 := by
  induction T with
  | done => rfl
  | call p next ih => simp [trace,run,ih]

def observed (I : Input n) : {t : ℕ} → Tree n A t → Finset (Vertex n)
| _, .done _ => ∅
| _, .call p next => p.touches I ∪ observed I (next (I.reply p))

theorem observed_count (T : Tree n A t) (I : Input n) :
    (T.observed I).card ≤ 2*(T.run I).2 := by
  induction T with
  | done => simp [observed,run]
  | call p next ih =>
    simp only [observed,run]
    apply le_trans (card_union_le _ _)
    apply le_trans (Nat.add_le_add (p.two I) (ih (I.reply p)))
    omega

theorem observed_budget (T : Tree n A t) (I : Input n) :
    (T.observed I).card ≤ 2*t :=
  (T.observed_count I).trans (Nat.mul_le_mul_left _ (T.cost I))

theorem agree {I J : Input n} (T : Tree n A t)
    (same : ∀ entry ∈ T.trace I, J.reply entry.1 = entry.2) :
    T.trace J = T.trace I ∧ T.run J = T.run I := by
  induction T with
  | done => exact ⟨rfl,rfl⟩
  | call p next ih =>
    rw [trace] at same
    have h : J.reply p = I.reply p := same _ (List.mem_cons_self ..)
    have a := ih (I.reply p) (fun x hx => same x (List.mem_cons_of_mem _ hx))
    simp only [trace,run,h,a.1,a.2,and_self]

end Tree
end Spanning
