import Directed.RouteQuery
namespace Directed.Routes
open Finset Potential
variable {V : Type} [Fintype V] [LinearOrder V] {G : V → V → Prop} [DecidableRel G]
    {U : Finset V} {a b : V} {B : ℚ} {f : V × V → ℚ} {R : ℚ} {x : V → ℚ}

open Poly
variable (G U a b B) {S : Solver}

def strip {X : Type} [DecidableEq X] (ok : Finset X → Bool) :
    List X → Finset X → Finset X × List (Finset X)
  | [],T => (T,[])
  | i::l,T =>
    let candidate := T.erase i
    let recs := strip ok l (if ok candidate then candidate else T)
    (recs.1,candidate::recs.2)

theorem stripped (h : Paths G U a b B x) (r : Reliable S) (l : List (Key V))
    {T : Finset (Key V)} (c : blocks G U a b B T x) :
    let e := strip (accepts G U a b B x S) l T
    e.1 ⊆ T ∧ blocks G U a b B e.1 x ∧
    (∀ i ∈ l, i ∈ e.1 → ¬ blocks G U a b B (e.1.erase i) x) ∧
    e.2.length = l.length ∧ ∀ L ∈ e.2, L ⊆ T := by
  induction l generalizing T with
  | nil => exact ⟨Subset.rfl,c,by simp, rfl, by simp [strip]⟩
  | cons i l ih =>
    let ok := accepts G U a b B x S
    let M := if ok (T.erase i) then T.erase i else T
    have small : M ⊆ T := by unfold M; split; exact erase_subset ..; exact Subset.rfl
    have e := accepts_iff G U a b B (T.erase i) h r
    have yes : blocks G U a b B M x := by unfold M; split; exact e.mp (by assumption); exact c
    obtain ⟨sub,v,irr,sz,d⟩ := ih yes
    refine ⟨sub.trans small,v,?_,congrArg Nat.succ sz,?_⟩
    · intro j hj m z
      rcases List.mem_cons.mp hj with rfl|a'
      · have t : ok (T.erase j) = true := e.mpr fun u n p =>
          z u n (fun w hw => p w (erase_subset_erase j (sub.trans small) hw))
        have g : j ∈ M := sub m
        simp [M,t] at g
      exact irr j a' m z
    · exact List.forall_mem_cons.mpr ⟨erase_subset ..,fun L a' => (d L a').trans small⟩

def shrink (S : Solver) (p : Plan V) :=
  let T := pool G U a b p
  strip (accepts G U a b B (price p.1) S) (T.sort (· ≤ ·)) T

theorem shrunk (r : Reliable S) {p : Plan V} (h : Valid G U a b B p) :
    let n := Fintype.card V
    let e := shrink G U a b B S p
    blocks G U a b B e.1 (price p.1) ∧ e.1.card ≤ n ∧
      e.2.length ≤ maximum n ∧ ∀ T ∈ e.2, T.card ≤ maximum n := by
  let T := pool G U a b p
  obtain ⟨sub,v,irr,sz,d⟩ := stripped G U a b B h.project r (T.sort (· ≤ ·)) (source G U a b B p h)
  have le := pool_size G U a b p
  exact ⟨v,thin G U a b B _ h.project v (fun i hi => irr i (by simpa using sub hi) hi),
    sz.trans_le ((length_sort _).trans_le le),fun L m => (card_le_card (d L m)).trans le⟩
end Directed.Routes
