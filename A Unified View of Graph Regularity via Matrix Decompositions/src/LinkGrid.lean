import LinkDepth
namespace GraphRegularity.Gate.Trial.Handoff
open Machine Addr Cost
variable {n r w j k κ U : ℕ} {τ ε : ℚ} {A : MatrixQ n} {g : Fin n → Fin n → Bool}
theorem leaves (t : Dynamic.Tree (Fin n)) : (Dynamic.nodes t).card ≤ 2^Dynamic.height t := by
  induction t with
  | leaf i => simp [Dynamic.nodes,Dynamic.height]
  | fork l r a b =>
    have u : 2^Dynamic.height l ≤ (2:ℕ)^max (Dynamic.height l) (Dynamic.height r) := by gcongr;omega
    have v : 2^Dynamic.height r ≤ (2:ℕ)^max (Dynamic.height l) (Dynamic.height r) := by gcongr;omega
    rw [Dynamic.nodes,Dynamic.height,pow_succ,mul_two]
    exact (@Finset.card_union_le (Fin n) (fun a b => Classical.propDecidable (a=b)) (Dynamic.nodes l) (Dynamic.nodes r)).trans (Nat.add_le_add (a.trans u) (b.trans v))
theorem height (n : ℕ) [NeZero n] : TableRun.depth (Balanced.tree n) = Nat.clog 2 n := by
  obtain ⟨_,hu,hh⟩ := Balanced.valid n
  have s := leaves (Balanced.tree n)
  rw [hu,Finset.card_univ,Fintype.card_fin] at s
  rw [TableRun.depth_eq]
  exact le_antisymm hh (Nat.clog_le_of_le_pow s)
def divisions (n r : ℕ) := 1+2*r*Nat.clog 2 n
def gridPlan : Unary.Plan := 1+2*Unary.dim*Unary.bound
def calibrator : Box (ℕ × ℕ) (ℕ × ℕ × ℕ) :=
  double.route (fun (n,r) => (n,r)) (fun (n,k) r => (k,(n,r))) ▷▷
  depth.carry (ℕ × ℕ) ▷▷
  gridPlan.run.route (fun (h,n,r) => ((r,h,0),n)) (fun ((r,h,_),d) n => (h,(n,r,d))) ▷▷
  drainN.route id (fun _ y => y)
def gridTime (n r : ℕ) :=
  let h := Nat.clog 2 n
  Box.join (addCost n) (Box.join (depthCost n) (Box.join (gridPlan.ticks (r,h,0)) h))
theorem calibratorT (n : ℕ) [NeZero n] (r : ℕ) :
    calibrator.Runs (gridTime n r) (n,r) (n,r,divisions n r) := by
  let h := Nat.clog 2 n
  let d := divisions n r
  unfold calibrator
  refine Box.Runs.seqT ?_ (((depthT n).keep (n,r)).seqT (Box.Runs.seqT (y:=(h,n,r,d)) ?_ ?_))
  · apply Box.wiring _ _ _ r (doubleT n) <;> rfl
  · apply Box.wiring _ _ _ n (gridPlan.proof (r,h,0)) <;> rfl
  · apply Box.wiring _ _ _ (n,r,d) (drainNT h) <;> rfl
end GraphRegularity.Gate.Trial.Handoff
