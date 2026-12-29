import Ram.Engine
import Ram.Panel
namespace Directed.Ram
open Finset Difference Maker Adaptive Serial Potential
attribute [local instance] Difference.ordering
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    {K : ℕ} {P : Finset (Pair V)} {U : Finset V} {w : Family V} {B : ℚ}

def familyRead (n : ℕ) := (1+5*n^2)+(1+5*n)+6
def setupFee (n : ℕ) :=
  let r := 2*n+1
  15+n*(familyRead n+2*(1+4*n)+12)+r*(26+2*(1+5*n))+
    squareFee r (40+2*(1+4*n)+2*(1+5*r)+8*Serial.width n)+
    n*(24+cellFee r+4*Serial.width n+(1+4*n))

def prepare (K : ℕ) (U : Finset V) (w : Family V) (B : ℚ) (j : Pair V) :=
  let u := seed U (w j)
  let t := scores G K (restore U u) j.1
  let z := combine u (fetch t.1)
  let d := encode (price z) (potential z)
  let n := Fintype.card V
  let a := Serial.load K (Serial.width n) (Difference.matrix G U j.1 j.2 B) d
  let f := engine a (jobs V)
  (f.1,t.2+setupFee n+f.2)

def prepFee (n : ℕ) := scoreFee n+setupFee n+overhead (2*n+1) n

omit [DecidableRel G] in
theorem restored_ok (s : Ready G K P U w B) (j : ↥P) :
    let x := restore U (seed U (w j.val))
    (∀ i, 0 ≤ x i) ∧ (∀ i, Whole K (x i)) := by
  constructor
  · intro i
    have h : 0 ≤ w j.val i := (Rat.cast_nonneg (K:=ℝ)).mp (s.valid.nn j i)
    unfold restore seed
    split_ifs <;> first | assumption | exact le_rfl | exact zero_le_one
  intro i
  unfold restore seed
  split_ifs <;> first | exact s.full j.val j.property i | exact Whole.zero | exact Whole.one

theorem prepare_spec (s : Ready G K P U w B) (hk : 0 < K) (kn : K ≤ Fintype.card V)
    (j : ↥P) :
    (prepare G K U w B j.val).1 = machine G K U w B j.val ∧
    (prepare G K U w B j.val).2 ≤ prepFee (Fintype.card V) := by
  obtain ⟨nn,gr⟩ := restored_ok G s j
  obtain ⟨x,y,_⟩ := scores_spec G hk nn gr j.val.1
  obtain ⟨f,h⟩ := seeded G s j
  have e := capacity G s kn j.val.1 j.val.2
  have m := load_spec e f (coeff G s.grid j.val.1 j.val.2) h
  have len : (jobs V).length = Fintype.card V := by simp [jobs]
  have a := engine_fee hk m e f (jobs V) len.le
  dsimp only [prepare]
  rw [x,engine_eq]
  refine ⟨rfl,Nat.add_le_add (Nat.add_le_add_right y _) ?_⟩
  simpa only [len,overhead,show Fintype.card (Node V)=2*Fintype.card V+1 by simp [Node,two_mul]] using! a
end Directed.Ram
