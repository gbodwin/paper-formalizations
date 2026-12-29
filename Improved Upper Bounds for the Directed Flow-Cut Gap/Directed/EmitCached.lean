import Directed.EmitPolicy
namespace Directed.Emit
open Poly Maker Finset Program
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    (U : Finset V) (a b : V) {n e : ℕ} (ix : V ≃ Fin n) (B : ℚ) (p : Packet V n e)

def pretest (S : Finset V) :=
  let live := reach G a b S
  let deleted := cache (univ.sort (· ≤ ·) : List V) fun j => reach G a b (S.erase j)
  decide (S ⊆ U) && live && decide (∀ j ∈ S, deleted.read j ≠ true)

def checked (w : Word (n+1)) :=
  let S := payload ix w
  let good := pretest G U a b S
  if w = label ix true S ∧ good = true then some S else none

def assemble (v : Fin n → Option (Finset V)) (g : V → ℚ) (f : Finset V → ℚ) :=
  ∑ k, ((∑ j, if (p.2 k).1 = label ix false {j} then g j else 0) +
    ((v k).map f).getD 0) * readQ (p.2 k).2

def inspect : Bool :=
  let v := cache (List.finRange n) fun k => checked G U a b ix (p.2 k).1
  let c := assemble ix p v.read
  primal G U a b (readX p) B &&
    decide ((∀ j : V, -1 ≤ c (fun i => if j=i then 1 else 0) (fun S => if j ∈ S then -1 else 0)) ∧
      dot (fun _ => -1) (readX p) = c (fun _ => 4*B) (fun _ => -1))

theorem pretest_eq (S : Finset V) : pretest G U a b S = validMask G U a b S := by
  simp only [pretest,cache_eq,validMask]

theorem assemble_eq (g : V → ℚ) (f : Finset V → ℚ) :
    assemble ix p (fun k => checked G U a b ix (p.2 k).1) g f = contract G U a b ix g f p.2 := by
  unfold assemble contract
  apply sum_congr rfl
  intro k _
  simp only [checked,pretest_eq,lookup]
  split <;> rfl

theorem inspect_eq : inspect G U a b ix B p = graphCheck G U a b ix B p := by
  apply Bool.eq_iff_iff.mpr
  simp only [inspect,graphCheck,Bool.and_eq_true,decide_eq_true_eq]
  simp only [cache_eq,column,bill,assemble_eq]

theorem cache_hit {X Y : Type} [DecidableEq X] (l : List X) (f : X → Y) (x : X) (h : x ∈ l) :
    (cache l f).entries.lookup x = some (f x) := by
  change (Online.table l f).lookup x = _
  rw [Online.lookup_table,ite_eq_left h]

theorem full_hits (S : Finset V) (j : V) (k : Fin n) :
    (cache (univ.sort (· ≤ ·) : List V) fun i => reach G a b (S.erase i)).entries.lookup j =
      some (reach G a b (S.erase j)) ∧
    (cache (List.finRange n) fun i => checked G U a b ix (p.2 i).1).entries.lookup k =
      some (checked G U a b ix (p.2 k).1) :=
  ⟨cache_hit _ _ _ (by simp),cache_hit _ _ _ (by simp)⟩
end Directed.Emit
