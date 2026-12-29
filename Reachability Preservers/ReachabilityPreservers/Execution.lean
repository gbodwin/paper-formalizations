import ReachabilityPreservers.Service
namespace ReachabilityPreservers.Service
open Finset Uniform
variable {V : Type*} [DecidableEq V] {G P : Graph V} {S : Finset V} {k : ℕ}
  {rank : V → ℕ}

abbrev Logs (V : Type*) (k : ℕ) := Graph V → (Fin k → V × V) → Fin k → V → List V

def Compatible (G : Graph V) (S : Finset V) (L : Logs V k) :=
  ∀ D ⊆ G, ∀ x ∈ samples k D, Valid D S x (L D x)

theorem compatible_exists (dag : Ranked G rank) (S : Finset V) (k : ℕ) :
    ∃ L : Logs V k, Compatible G S L := by
  classical
  have h (D : Graph V) (a : D ⊆ G) (x : Fin k → V × V) := total
    (G := D) (rank := rank) (fun e m => dag e (a m)) S x
  refine ⟨fun D x => if a : D ⊆ G then (h D a x).choose else fun _ _ => [],
    fun D a x _ => ?_⟩
  simp only [dite_eq_left a]
  exact (h D a x).choose_spec

noncomputable def row (G P : Graph V) (S : Finset V) (L : Logs V k)
    (x : Fin k → V × V) :=
  let z := run P S (initial G) (L G x) (energy G S)
  (z.1.map x,z.2)

noncomputable def stop (G P : Graph V) (S : Finset V) (rank : V → ℕ) (b cost : ℕ) :
    Uniform.Result V :=
  let charge := cost + auditCharge G P rank b S
  if G.card ≤ 2*(Jump.detect G P rank b S).card then ⟨G,false,charge⟩
  else ⟨prune P G.toList G,true,charge⟩

/-- Same row space as Uniform.law, with decisions and costs computed from the
queue logs. These logs describe potential executions, including canceled tails. -/
noncomputable def simulate (P : Graph V) (S : Finset V) (rank : V → ℕ) (b : ℕ) (L : Logs V k) :
    ℕ → Graph V → Multiset (Uniform.Result V)
  | 0, D => {⟨D,false,0⟩}
  | m+1, D => (samples k D).val.bind fun x =>
    let z := row D P S L x
    match z.1 with
    | none => Multiset.replicate (mass k m) (stop D P S rank b z.2)
    | some e => (simulate P S rank b L m (D.erase e)).map (Uniform.add z.2)

open scoped Classical in
theorem same_law (dag : Ranked G rank) (src : ∀ p ∈ P, p.1 ∈ S)
    (hs : 0 < S.card) (b : ℕ) (L : Logs V k) (h : Compatible G S L) (m : ℕ) :
    simulate P S rank b L m G = Uniform.law P S rank b k m G := by
  induction m generalizing G with
  | zero => rfl
  | succ m ih =>
    rw [simulate,Uniform.law]
    apply Multiset.bind_congr
    intro x hx
    have hx' : x ∈ samples k G := mem_val.mp hx
    have eq := exact_row dag src hx' hs (h G (by rfl) _ hx')
    change row G P S L x = _ at eq
    rw [eq]
    split
    · rfl
    next z =>
      let e := winner G P (scans S) x z
      have t := ih (G := G.erase e) (fun a ha => dag a (mem_erase.mp ha).2)
        (fun D d => h D (d.trans (erase_subset _ _)))
      exact congrArg (Multiset.map (Uniform.add (raceCharge G S x e))) t

/-- At the level of full-array scheduling including idle slots, one pass
per tick visits k slots. The stopping tick is bounded by the winner's
service time, or by the remaining potential on the single failed row. -/
theorem full_passes (hs : 0 < S.card) (e : V × V) {x : Fin k → V × V}
    (hx : x ∈ samples k G) :
    raceCharge G S x e + k*scans S [] G e ≤ 5*k*scans S [] G e ∧
    failedCharge G S x + k*energy G S ≤ 3*k*energy G S := by
  constructor
  · nlinarith only [race_le G hs x e]
  nlinarith only [failed_le hs x hx]

end ReachabilityPreservers.Service
