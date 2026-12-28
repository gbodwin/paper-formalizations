import RestorableShortestPaths.PortRelay

namespace RestorableShortestPaths.Distributed.Truncated.PortRelay
open Local Blocks PortMarks

variable {n m H B bits c σ q : Nat} {G : Graph (Fin n)} {P : Neighbors n}
    {A : State n} {a : Shift (addresses₁ n) q} {U : Memory n (addresses₁ n)}

def collect (P : Neighbors n) (R : Tables n) (U : Memory n (addresses₁ n)) (H B σ : Nat)
    (x s : Fin n) (e : Arc (Fin n)) :=
  ((List.range H).filterMap fun j => send P R U H B σ j x s e).reverse

theorem collect_eq (hp : Input G P) (h : Links G A U H B σ) (x s : Fin n) (e : Arc (Fin n)) :
    collect P (original A H B) U H B σ x s e = (plan₁ A U s e H B H).collect H x := by
  apply congrArg List.reverse
  apply List.filterMap_congr
  intro j hj
  exact send_eq hp h j (List.mem_range.mp hj) x s e

def oneRow (P : Neighbors n) (R : Tables n) (A : State n)
    (U : Memory n (addresses₁ n)) (H B σ : Nat) (x s : Fin n) (e : Arc (Fin n)) :=
  let baseRow := old R H s x
  if (baseRow.bind (fun r => r.find H e)).isSome then
    (publish (one e) (R s) (row A s) (U (id₁ n (s,e))) H B x).map fun d =>
      Record.mk d (collect P R U H B σ x s e)
  else baseRow

def lower (P : Neighbors n) (raw : Mail n) (A : State n)
    (U : Memory n (addresses₁ n)) (bits σ H B : Nat) : Mail n :=
  let R := baseFrom bits σ (stored H B) raw
  fun x => stream bits H (capacity₁ σ H B) (Blocks.source n)
    (sparseAt R H B x (oneRow P R A U H B σ x))

theorem lower_eq (hp : Input G P) (prep : Preparation G A a bits σ (stored H B))
    (links : Links G A U H B σ) :
    lower P (sendBase A bits σ (stored H B)) A U bits σ H B = sendLower A U bits σ H B := by
  have he : baseFrom bits σ (stored H B) (sendBase A bits σ (stored H B)) =
      original A H B := funext (baseFrom_eq prep)
  funext x
  simp only [lower,he,sendLower]
  have rowEq (s : Fin n) (e : Arc (Fin n)) :
      oneRow P (original A H B) A U H B σ x s e = intermediate A U s H B x [e] := by
    simp only [oneRow,old_eq,collect_eq hp links,intermediate,tested,posted₁,original]
    rfl
  rw [show oneRow P (original A H B) A U H B σ x =
    fun s e => intermediate A U s H B x [e] from funext fun s => funext (rowEq s)]
  rfl

end RestorableShortestPaths.Distributed.Truncated.PortRelay
