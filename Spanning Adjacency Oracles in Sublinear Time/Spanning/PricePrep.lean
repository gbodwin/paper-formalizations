import Spanning.EdgesLoop
import Spanning.FinishNames
import Spanning.RankCharged

namespace Spanning.Price
open Finset Prepare Shuffle Memory.CPU
variable {n : ℕ}

theorem gathered (I : Input n) (k : ℕ) (t : Vertex n → List ℕ) :
    let q := collect I k t (List.finRange n)
    q.val = ordered I k t ∧ q.steps ≤ 13*n+1+33*∑ v, (sample I v k (t v)).queries := by
  have h := collect_ok I k t (List.finRange n) (List.nodup_finRange _)
  have e : (List.finRange n).toFinset = univ := by ext; simp
  rw [e,List.length_finRange] at h
  exact h

/-- Given generated ranks and colors, initialize and fill the cluster names,
collect incidences in order, deposit the stars and consume the stream.
The fixed overhead includes degree acquisition and initialization of
the reusable identity scratch array. -/
noncomputable def construction (I : Input n) (m : Mode) (D C r : ℕ) (p : Prepare.Tape n) :=
  let a := names I D C p.1
  let b := collect I (Color.samples n C r) p.2 (List.finRange n)
  let q := assemble m a.val b.val
  (⟨q.val,a.steps+b.steps+q.steps+12*n+7⟩ : Memory.CPU.Task (Regular.Tables n))

theorem construction_cost (I : Input n) (m : Mode) (D C r : ℕ) (p : Prepare.Tape n) :
    let q := construction I m D C r p
    let z := realize I m D C r p
    q.val = z.val ∧ q.steps ≤ 52*n+16+33*incidences I D C r p+z.steps := by
  have a := names_cost I D C p.1
  have b := gathered I (Color.samples n C r) p.2
  dsimp only at a b
  simp only [construction,realize,a.1,b.1,incidences]
  refine ⟨trivial,?_⟩
  omega

def limit (n C r : ℕ) :=
  52*n+16+33*(426*n*C^2*Nat.clog 2 n+n*Color.samples n C r)+
    Prepare.budget n (Color.samples n C r)

theorem construction_success (I : Input n) (m : Mode) (D C r : ℕ) (p : Prepare.Tape n)
    (ok : Shuffle.Good I m D C r p) :
    let q := construction I m D C r p
    let H := Prepare.output I m D C r p
    Regular.Decodes m I (some q.val) H ∧ quality I.graph m D C r H ∧
      q.steps ≤ limit n C r := by
  have h := construction_cost I m D C r p
  dsimp only at h ⊢
  rw [h.1]
  exact ⟨ok.1,ok.2.2.1,h.2.trans (Nat.add_le_add
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ ok.2.2.2) _) ok.2.1)⟩

end Spanning.Price
