import JobSafety
namespace CheckTemporal
open RestorableShortestPaths Binary Distributed Truncated Local Blocks DeliveryBudget Discovery
variable {n c σ H bits j t k m q : Nat} {x : Fin n} {N : List (Fin n)}
  {P P' : Neighbors n} {A A' : State n} {a a' : Shift (addresses₁ n) q}
  {net net' : Inputs n} {S S' : Finset (Fin n)}

variable {raw raw' : Mail n} {U U' : Memory n (addresses₁ n)}
open PortRelay

def batch (P : Neighbors n) (R : Tables n) (U : Memory n (addresses₁ n)) (H B σ j : Nat) :
    Lines n := fun y _ => pad (capacity₁ σ H B) (outgoing P R U H B σ j y)

theorem exchanges_safe (hn : 2 ≤ n) (limit : WireLimit n c bits q) (hp : P x=P' x)
    (ha : A x=A' x) (hu : ∀ i, U i x=U' i x) (r : near (P x) x raw raw') (σ H B : Nat) :
    Safe (P x) x (fun y _ => exchanges P raw A U bits σ H B y)
      (fun y _ => exchanges P' raw' A' U' bits σ H B y)
      (near (P x) x (PortRelay.lower P raw A U bits σ H B) (PortRelay.lower P' raw' A' U' bits σ H B)) := by
  let R := baseFrom bits σ (stored H B) raw
  let R' := baseFrom bits σ (stored H B) raw'
  have hx : ∀ s, R s x = R' s x := site_eq r.1 bits σ (stored H B)
  have hr : ∀ y ∈ P x, ∀ s, R s y = R' s y := fun y hy => site_eq (r.2 y hy) bits σ (stored H B)
  let F := batch P R U H B σ
  let G := batch P' R' U' H B σ
  have recv (t) (prior : Prior (P x) x F G t) (y) (hy : y ∈ P x) (j) (hj : j < t) :
      outgoing P R U H B σ j y = outgoing P' R' U' H B σ j y :=
    decoded (PortRelay.limits limit (ids₁_bound hn) _ _) (PortRelay.limits limit (ids₁_bound hn) _ _)
      (prior j hj y hy)
  have hf : ∀ j, Fixed (F j) (capacity₁ σ H B) := fun _ _ _ => pad_length ..
  have hg : ∀ j, Fixed (G j) (capacity₁ σ H B) := fun _ _ _ => pad_length ..
  have hb := rounds_safe hf hg (fun j prior _ =>
    congrArg (pad _) (batch_local hp hu hx hr j (recv j prior))) H
  have eq (P : Neighbors n) (raw : Mail n) (A : State n) (U : Memory n (addresses₁ n)) :
      (fun y _ : Fin n => exchanges P raw A U bits σ H B y) =
        cat (rounds (batch P (baseFrom bits σ (stored H B) raw) U H B σ) H)
          (fun y _ => PortRelay.lower P raw A U bits σ H B y) := by
    unfold batch
    rw [← slots_rounds _ (fun j y => outgoing P (baseFrom bits σ (stored H B) raw) U H B σ j y)]
    rfl
  rw [eq,eq P' raw' A' U']
  refine (hb.next (rounds_fixed hf H) (rounds_fixed hg H)
    (q:=near (P x) x (PortRelay.lower P raw A U bits σ H B) (PortRelay.lower P' raw' A' U' bits σ H B))
    ?_).weaken And.right
  intro prior
  have row := row_local hp ha hu hx hr (recv H prior)
  have hl : PortRelay.lower P raw A U bits σ H B x = PortRelay.lower P' raw' A' U' bits σ H B x := by
    unfold PortRelay.lower
    apply congrArg
    unfold R R' at row hx
    rw [row]
    funext i
    simp only [sparseAt,active,offset,allNear,query,hx]
    rfl
  exact fixed_out (fun _ => hl) (fun v => ⟨hl,v⟩)
#print axioms exchanges_safe
end CheckTemporal
