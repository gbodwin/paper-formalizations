import PortPaths
set_option autoImplicit false
open Hierarchy Hierarchy.Hop Hierarchy.Hop.Weighted Modular21
open scoped Classical
noncomputable section
namespace Ports
open Layout
variable {W P Q : Type} {K l : ℕ} (B : Box W P K)

structure Routes (B : Box W P K) (Q : Type) where
  ask : Q → Bool → P
  inject : Function.Injective ask
  direct : ∀ q, ∃ n, Walk B.graph.edge (B.port false (ask q false)) (B.port true (ask q true)) n

theorem Routes.metric (R : Routes B Q) (q : Q) :
    let x := B.port false (R.ask q false)
    let y := B.port true (R.ask q true)
    B.graph.Shortest x y 0 ∧ B.graph.cost x y 0 = B.D := by
  obtain ⟨_,w⟩ := R.direct q
  have go : ∀ {a b n}, Walk B.graph.edge a b n → B.graph.Path a b 0 := by
    intro a b n g
    induction g with
    | nil => exact .nil _
    | step e => exact .up e
    | join _ _ u v => exact .join u v
  exact ⟨⟨go w,by intros;unfold Weighted.cost;omega⟩,by simp [Weighted.cost,B.ends]⟩

variable (F : Alphabet l) [NeZero F.modulus] (hl : 2 ≤ l)

def firstRoutes : Routes (firstBox F hl) (Request F) where
  ask := ask F
  inject := askInj F hl
  direct q := by
    have go (i : ℕ) (h : i ≤ l) : Walk (base F).edge (path F q 0) (path F q i) i := by
      induction i with
      | zero => exact .nil _
      | succ i ih => exact .join (ih (by omega)) (.step (pathEdge F q h))
    have a := go l le_rfl
    simp only [path,beginRun,min_self,Nat.zero_min] at a
    exact ⟨l,a⟩

variable [Inhabited W] (π : Letter F ≃ P) (R : Routes B Q)
def arrive (q : Next F Q) (i : ℕ) :=
  (layout F π).enter B (walk F π R.ask q i) (R.ask q.2 (!side i))
def depart (q : Next F Q) (i : ℕ) :=
  (layout F π).exit B (walk F π R.ask q i) (R.ask q.2 (side i))

theorem cross (q : Next F Q) {i : ℕ} (h : i < 2*l) :
    (nextBox F π B hl).graph.edge (depart B F π R q i) (arrive B F π R q (i+1)) := by
  unfold arrive
  rw [side_next,Bool.not_not]
  exact Edge.seam (walkEdge F π R.ask q h)

theorem localTrip (q : Next F Q) {i : ℕ} (h : i ≤ 2*l) :
    ∃ n, Walk (nextBox F π B hl).graph.edge (arrive B F π R q i) (depart B F π R q i) n := by
  let L := layout F π
  let j := walk F π R.ask q i
  by_cases u : L.inner j
  · obtain ⟨n,w⟩ := R.direct q.2
    refine ⟨n,?_⟩
    unfold arrive depart enter Layout.exit
    rw [walkRow F π R.ask q h]
    cases s : side i with
    | true => exact w.map (L.put j) (fun _ _ e => Edge.normal u ((congrArg side
        (walkRow F π R.ask q h)).trans s) e)
    | false => exact w.rev.map (L.put j) (fun _ _ e => Edge.reversed u ((congrArg side
        (walkRow F π R.ask q h)).trans s) e)
  have e : arrive B F π R q i=depart B F π R q i := L.outside rfl u
  rw [e]
  exact ⟨0,.nil _⟩

def nextRoutes : Routes (nextBox F π B hl) (Next F Q) where
  ask := askNext F π R.ask
  inject := injectNext F π R.ask hl R.inject
  direct q := by
    have go (i : ℕ) (h : i ≤ 2*l) : ∃ n, Walk (nextBox F π B hl).graph.edge
        (arrive B F π R q 0) (depart B F π R q i) n := by
      induction i with
      | zero => exact localTrip B F hl π R q h
      | succ i ih =>
        obtain ⟨_,a⟩ := ih (by omega)
        obtain ⟨_,b⟩ := localTrip B F hl π R q h
        exact ⟨_,.join (.join a (.step (cross B F hl π R q h))) b⟩
    have e (b : Bool) : (layout F π).idx (terminal (W:=W) F π b (askNext F π R.ask q b)) =
        walk F π R.ask q (if b then 2*l else 0) := by
      exact Prod.ext (Fin.ext (by change (endRow (2*l) b).val = min (if b then 2*l else 0) (2*l);cases b <;> simp [endRow])) rfl
    have a : (nextBox F π B hl).port false (askNext F π R.ask q false) = arrive B F π R q 0 :=
      (layout F π).outside (e false) (border F π false _)
    have b : (nextBox F π B hl).port true (askNext F π R.ask q true) = depart B F π R q (2*l) :=
      (layout F π).outside (e true) (border F π true _)
    rw [a,b]
    exact go _ le_rfl
end Ports
end
