import SymCalibrate
namespace GraphRegularity.Gate.Trial.Symmetric
open Machine Addr Cost LearnRun
variable {n b k w j κ U : ℕ} {τ ε a C : ℚ} {A F : MatrixQ n} {z : DistQ n}
def wide (n b : ℕ) := Expr.width (adjOps n) (b+4)
def sizePlan (x y : Unary.Plan) := Unary.size (4*(x*5+x*(x*3+1)+1)+6) (y+4)
def plan := Unary.plan Unary.dim (sizePlan Unary.dim Unary.bound) Unary.factor
theorem planEq (n b κ : ℕ) : plan.value (n,b,κ) = wd n (wide n b) κ := by
  rw [plan,Unary.planV];rfl
theorem extra (n b : ℕ) : b+4 ≤ wide n b := Nat.le_add_left _ _
theorem more (n b : ℕ) : b ≤ wide n b := (Nat.le_add_right b 4).trans (extra n b)
theorem targetBits (h : WL.Sized b A) (ha : Bits b (a:ℝ)) (hc : Bits b (C:ℝ)) (he : Bits b (ε:ℝ)) :
    Bits (wide n b) (target A a C ε:ℝ) := by
  have u := Nat.le_add_right b 4
  have l := small (h.mono u) (ha.mono u) (hc.mono u) (he.mono u) (by omega)
  rw [← value]
  exact (Expr.valBits l.1).mono (by unfold wide Expr.width;gcongr;exact l.2)
def source (b κ : ℕ) (A : MatrixQ n) (a C ε : ℚ) : Raw :=
  ((n,b,κ),Compact.pack (spec n (8*κ) a C ε),Compact.pack (Compact.matrix A))
def initial (w j : ℕ) (A : MatrixQ n) (a C ε : ℚ) : Base :=
  (n,table w (spec n j a C ε),mcode w A)
def init := setup plan ▷▷ expand
def initCost (n b κ : ℕ) := Box.join (setupTime plan n b κ) (Compact.charge n 8 (wd n (wide n b) κ))
theorem initT (h : WL.Sized b A) (ha : Bits b (a:ℝ)) (hc : Bits b (C:ℝ)) (he : Bits b (ε:ℝ))
    (κ : ℕ) :
    init.Runs (initCost n b κ) (source b κ A a C ε)
      (initial (wd n (wide n b) κ) (8*κ) A a C ε) := by
  let s := Compact.pack (spec n (8*κ) a C ε)
  let m := Compact.pack (Compact.matrix A)
  let w := wd n (wide n b) κ
  let v := (n,w,s,m)
  have u : (setup plan).Runs (setupTime plan n b κ) (source b κ A a C ε) v := by
    unfold setup
    refine ((plan.proof (n,b,κ)).keep (s,m)).seqT (Box.Runs.seqT (y:=(κ,v)) ?_ ?_)
    · apply Box.wiring _ _ _ (κ,v) (drainNT b) <;> simp only [v,w,planEq]
    · apply Box.wiring _ _ _ v (drainNT κ) <;> rfl
  apply u.seqT
  let k := wide n b
  let K := Expr.width (adjOps n) (bits n k κ)
  have l : bits n k κ ≤ K := Nat.le_add_left _ _
  have t := (extra n b).trans ((roomK n k κ).trans l)
  have r : b ≤ K := (Nat.le_add_right b 4).trans t
  have g : ∀ x ∈ spec n (8*κ) a C ε, Fits (K+1) (rep x) := by
    apply Compact.fit01
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
    · exact fits_bits (WL.natBit ((hasRoom n k κ).trans l))
    · exact fits_bits (WL.natBit ((roomJ n k κ).trans l))
    · exact fits_bits (he.mono r)
    · exact fits_bits (ha.mono r)
    · exact fits_bits (hc.mono r)
    · exact fits_bits (by simpa using WL.natBit (show 4 ≤ K by omega))
  have z := Compact.prepare (fun n h m => (n,h,m)) (fun _ => none) _ A g (Compact.matrix_fit A h r)
  exact ⟨_,z,rfl,rfl⟩
end GraphRegularity.Gate.Trial.Symmetric
