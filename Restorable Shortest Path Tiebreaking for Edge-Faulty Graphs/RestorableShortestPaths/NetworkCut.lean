import RestorableShortestPaths.SixCycle
import Mathlib.Data.Fintype.EquivFin

/-! Synchronous local-state networks with finite messages. A node sends
a possibly different packet to every neighbor in each round. State spaces
and local computations are unrestricted. Silence is represented by a
distinguished packet. A round counter may be stored in the state. -/
namespace RestorableShortestPaths.Precision.SixCycle

structure LocalAlgorithm (S M : Type*) where
  send : V → S → V → M
  update : V → S → (V → M) → S
  readParentTwo : S → Bool

variable {S M : Type*} [Inhabited M] [Fintype M]

abbrev Table (M : Type*) := V → V → M

def LocalAlgorithm.packets (a : LocalAlgorithm S M) (st : V → S) : Table M :=
  fun u v => if G.adj u v then a.send u (st u) v else default

def LocalAlgorithm.step (a : LocalAlgorithm S M) (st : V → S) : V → S :=
  fun v => a.update v (st v) (fun u => a.packets st u v)

def LocalAlgorithm.execute (a : LocalAlgorithm S M) : ℕ → (V → S) → V → S
  | 0,st => st
  | k+1,st => a.execute k (a.step st)

def glue (l r : V → S) : V → S := fun v => if leftSide v then l v else r v

noncomputable def encode (t : Table M) : ℕ := (Fintype.equivFin (Table M) t).val

noncomputable def decode (n : ℕ) : Table M :=
  if h : n<Fintype.card (Table M) then (Fintype.equivFin _).symm ⟨n,h⟩ else default

theorem unpack (t : Table M) : decode (encode t)=t := by
  simp [decode,encode]

private def merged (a : LocalAlgorithm S M) (st : V → S) (incoming : Table M)
    (side : Bool) : V → S := fun v => a.update v (st v)
      (fun u => if leftSide u=side then a.packets st u v else incoming u v)

noncomputable def LocalAlgorithm.cut (a : LocalAlgorithm S M) : CutMachine (V → S) (V → S) where
  sendL st := encode (a.packets st)
  sendR st := encode (a.packets st)
  recvL st bits := merged a st (decode bits) true
  recvR st bits := merged a st (decode bits) false
  output st := a.readParentTwo (st 3)

omit [Fintype M] in
private theorem glue_step (a : LocalAlgorithm S M) (l r : V → S) :
    glue (merged a l (a.packets r) true) (merged a r (a.packets l) false) = a.step (glue l r) := by
  funext v
  cases h : leftSide v <;> simp only [glue,merged,LocalAlgorithm.step,h,ite_false,ite_true,
    Bool.false_eq_true]
  all_goals
    congr 1
    funext u
    cases hu : leftSide u <;> simp [hu,LocalAlgorithm.packets,glue]

theorem step_simulation (a : LocalAlgorithm S M) (k : ℕ) (l r : V → S) :
    a.cut.run k l r=a.readParentTwo (a.execute k (glue l r) 3) := by
  induction k generalizing l r with
  | zero => rfl
  | succ k ih =>
    simp only [CutMachine.run,LocalAlgorithm.execute]
    rw [ih]
    simp only [LocalAlgorithm.cut,unpack,glue_step]

/-- Every finite-message local algorithm on this graph fails on some
admissible input, no matter what fixed finite latency is claimed. The
initial state of an entire side may depend arbitrarily on its own private
edge weight and all public data, including all vertex identifiers. -/
theorem no_local_spt (a : LocalAlgorithm S M) (rounds : ℕ) (l r : ℕ → V → S) :
    ¬∀ x y, x≠y → ∃ p, Opt G (weights x y) 0 3 p ∧
      (a.readParentTwo (a.execute rounds (glue (l x) (r y)) 3)=true ↔ (2,3) ∈ p) := by
  intro all
  apply no_bounded_spt a.cut (Fintype.card (Table M)) (Fintype.card (Table M)) rounds
    (fun st => (Fintype.equivFin _ (a.packets st)).isLt.le)
    (fun st => (Fintype.equivFin _ (a.packets st)).isLt.le) l r
  intro x y hn
  obtain ⟨p,hp,hh⟩ := all x y hn
  exact ⟨p,hp,by rwa [step_simulation]⟩

end RestorableShortestPaths.Precision.SixCycle
