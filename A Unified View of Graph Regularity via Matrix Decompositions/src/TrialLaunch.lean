import TrialWidth
namespace GraphRegularity.Gate.Trial
open Machine Addr Cost LearnRun
variable {α : Type} {n κ k r U s : ℕ} {A : MatrixQ n} {q : OracleQ n} {o : Weak.Port α}
variable {x : DistQ n} {τ : ℚ}
abbrev Raw := Unary.Params × Store × Store
def raw (k κ : ℕ) (τ : ℚ) (A : MatrixQ n) : Raw :=
  ((n,k,κ),Compact.pack (Orbit.fields n (8*κ) τ),Compact.pack (Compact.matrix A))
def setup (p : Unary.Plan) : Box Raw Input :=
  p.run.carry (Store × Store) ▷▷
  drainN.route (fun (((n,k,j),w),h,m) => (k,(j,n,w,h,m))) (fun _ u => u) ▷▷
  drainN.route id (fun _ u => u)
def setupTime (p : Unary.Plan) (n k κ : ℕ) :=
  Box.join (p.ticks (n,k,κ)) (Box.join k κ)
theorem setupT (p : Unary.Plan) (k κ : ℕ) (τ : ℚ) (A : MatrixQ n) :
    (setup p).Runs (setupTime p n k κ) (raw k κ τ A) (input (p.value (n,k,κ)) (8*κ) τ A) := by
  let h := Compact.pack (Orbit.fields n (8*κ) τ)
  let m := Compact.pack (Compact.matrix A)
  let v := (n,p.value (n,k,κ),h,m)
  unfold setup
  refine ((p.proof (n,k,κ)).keep (h,m)).seqT (Box.Runs.seqT (y:=(κ,v)) ?_ ?_)
  · apply Box.wiring _ _ _ (κ,v) (drainNT k) <;> rfl
  · apply Box.wiring _ _ _ v (drainNT κ) <;> rfl
def ordered (o : Weak.Port α) := setup Unary.standard ▷▷ compact o
def truncated (o : Weak.Port α) := setup Unary.quick ▷▷ fast o
def orderedLocal (n k κ : ℕ) := Box.join (setupTime Unary.standard n k κ) (localTime n k κ)
def truncatedLocal (n k κ : ℕ) := Box.join (setupTime Unary.quick n k κ) (fastLocal n k κ)
theorem orderedT [NeZero n] (ho : port o q k κ U) (ha : WL.Sized k A) (ht : Bits k (τ:ℝ)) :
    let w := wd n k κ
    (ordered o).Runs (orderedLocal n k κ + calls n * U) (raw k κ τ A)
      (win w (8*κ) τ A (fullWord q κ U ha ht).1) := by
  intro w
  have u := setupT Unary.standard k κ τ A
  rw [Unary.standardV] at u
  exact (u.seqT (compactT ho ha ht)).mono (by dsimp only [orderedLocal,Box.join];omega)
theorem truncatedT [NeZero n] {ε : ℚ} (ho : port o q (toleranceBits n k κ) κ U)
    (ha : WL.Sized k A) (he : Bits k (ε:ℝ)) :
    let w := wd n (toleranceBits n k κ) κ
    (truncated o).Runs (truncatedLocal n k κ + fastCalls n * U) (raw k κ ε A)
      (endSeek w (8*κ) (n+1) (threshold A ε κ) A (Machine.start A ε q (order n) κ U).1) := by
  intro w
  have u := setupT Unary.quick k κ ε A
  rw [Unary.quickV] at u
  exact (u.seqT (fastT ho ha he)).mono (by dsimp only [truncatedLocal,Box.join];omega)
end GraphRegularity.Gate.Trial
