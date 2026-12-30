import PortProjection
set_option autoImplicit false
open Hierarchy Hierarchy.Hop Hierarchy.Hop.Weighted Modular21
open scoped Classical
noncomputable section
namespace Ports
open Layout Modular
variable {W P Q : Type} {K l : ℕ} {B : Box W P K} (R : Data B l Q)
  (F : Alphabet l) [NeZero F.modulus] (hl : 2 ≤ l) [Inhabited W] (π : Letter F ≃ P)

omit [NeZero F.modulus] in
theorem stamp (q : Next F Q) (b : Bool) :
    (layout F π).idx (terminal (W:=W) F π b (askNext F π R.ask q b)) =
      walk F π R.ask q (if b then 2*l else 0) :=
  Prod.ext (Fin.ext (by change (endRow (2*l) b).val = min (if b then 2*l else 0) (2*l)
                        cases b <;> simp [endRow])) rfl

omit [Inhabited W] in
theorem zeroTrip {G : Weighted W} {x y : W} {n : ℕ} (w : Walk G.edge x y n) :
    G.Path x y 0 := by
  induction w with
  | nil => exact .nil _
  | step e => exact .up e
  | join _ _ i j => exact .join i j

def rail (q : Next F Q) : Rail (table R F hl π) q K (2*l) ((2*l-1)^K)
    ((nextBox F π B hl).port false (askNext F π R.ask q false))
    ((nextBox F π B hl).port true (askNext F π R.ask q true)) where
  entry := arrive B F π R.toRoutes q
  exit := depart B F π R.toRoutes q
  phase a := (unpack F a).1.val
  first := ((layout F π).outside (stamp R F π q false) (border F π false _)).symm
  last := ((layout F π).outside (stamp R F π q true) (border F π true _)).symm
  same i _ := by rw [tagK R,tagK R];rfl
  index i g := by rw [tagK R,retrieve];exact min_eq_left g
  visited i g := by
    rw [tagK R]
    change hits R F π q K _
    simp only [hits,lt_self_iff_false,ite_false,ite_true]
    exact ⟨i,g,rfl⟩
  cross _ g := cross B F hl π R.toRoutes q g
  localPath _ g := zeroTrip (localTrip B F hl π R.toRoutes q g).choose_spec
  weight u v e _ _ n := by
    rw [tagK R,tagK R] at n
    rw [tagK R,tagK R,retrieve,retrieve]
    rcases (layout F π).classify B e with t|⟨i,j,u,g,rfl,rfl⟩
    · exact (n (congrArg _ t.1)).elim
    refine ⟨g.1,?_⟩
    change span l K ≤ (layout F π).level B (span l K) _ - (layout F π).level B (span l K) _
    rw [(layout F π).weight B _ g];omega
  rigid a f g := by
    rw [tagK R] at f g
    change Forward _ _ _ (name F ((layout F π).idx (terminal F π false _))) _ at f
    change Forward _ _ _ _ (name F ((layout F π).idx (terminal F π true _))) at g
    rw [stamp] at f g
    rw [tagK R]
    exact rigid R F hl π q f g

def Valid := ∀ q, Chain R.table q K (B.port false (R.ask q false)) (B.port true (R.ask q true))

theorem grow (p : Valid R) : Valid (nextData R F hl π) := by
  intro q
  refine .node R.positive (rail R F hl π q) ⟨fun a =>
    Nat.le_of_lt_succ (unpack F a).1.isLt, (nextBox F π B hl).cells.root _ _⟩ ?_
  intro i u v
  have g := (copy R F hl π q u v).transfer (p q.2) le_rfl
  change Chain _ _ _ ((layout F π).put _ (turn (side i) _ _))
    ((layout F π).put _ (turn (side i) _ _)) at g
  change Chain _ _ _ (arrive B F π R.toRoutes q i) (depart B F π R.toRoutes q i)
  unfold arrive depart enter Layout.exit
  rw [walkRow F π R.ask q v.le]
  cases s : side i <;> rw [s] at g <;> exact g
end Ports
end
