import Directed.Probes
namespace Directed.Cost
open Program Witness Finset

variable {V J : Type} [LinearOrder V] [Fintype V] [LinearOrder J] [Fintype J]
    (G : V → V → Prop) [DecidableRel G] (pair : J → V × V)
    (U : Finset V) (w : J → V → ℚ) (B ε F : ℚ) (D : ℕ)

def refill (U : Finset V) (w d : J → V → ℚ) (j : J) :=
  filling G U (w j) (d j) (pair j).1 (pair j).2 B ε U.card ∅

/-- Eager entry-by-entry model. Each cell of the next weight table may
recompute the entire replacement support. Matching counts are per cell. -/
def stage (coin : ℕ → ℕ → Bool) :=
  let dm := table (fun j => metric G (w j) (pair j).1)
  let d := view dm
  let M := mass U w / F
  let H := univ.filter fun p : V × V => M < value d p.1 p.2
  let z := sweepCost U w d M coin (2*(D+1)) H
  let A := U \ z.1
  let r := fun j => refill G pair B ε A w d j
  let wm := table (fun j x => if x ∈ A then if x ∈ (r j).1 then 4*w j x else 0 else 1)
  ((A, view wm), Fintype.card J * Fintype.card V + (∑ j, Fintype.card V * (r j).2), z.2)

def pathsPer (n j : ℕ) := j*n+j*(n*n)
def testsPer (n j D : ℕ) := 2*(D+1)*(n^2*(j*(2*n+1)))

theorem stage_spec (coin : ℕ → ℕ → Bool) :
    let z := stage G pair U w B ε F D coin
    z.1 = one G pair U w B ε F D coin ∧
    z.2.1 ≤ pathsPer (Fintype.card V) (Fintype.card J) ∧
    z.2.2 ≤ testsPer (Fintype.card V) (Fintype.card J) D := by
  let d := view (table (fun j => metric G (w j) (pair j).1))
  let M := mass U w / F
  let H := univ.filter fun p : V × V => M < value d p.1 p.2
  obtain ⟨ha,hb⟩ := Cost.sweep_spec U w d M coin (2*(D+1)) H
  let A := pruned U w d M coin D
  let r := fun j => refill G pair B ε A w d j
  have e : (fun j x => if x ∈ A then if x ∈ (r j).1 then 4*w j x else 0 else 1)
      = Program.next G pair A w d B ε := by
    funext j x
    unfold r refill
    rw [(filling_spec ..).1]
    rfl
  have h : ∑ j, Fintype.card V * (r j).2 ≤ Fintype.card J*(Fintype.card V * Fintype.card V) := by
    calc
      _ ≤ ∑ _ : J, Fintype.card V * Fintype.card V := by
        apply sum_le_sum
        intro j _
        exact Nat.mul_le_mul_left _ ((filling_spec ..).2.trans (card_le_univ A))
      _ = _ := by simp
  dsimp only [stage,one,pruned,H,d,M] at ha ⊢
  rw [ha]
  exact ⟨congrArg (fun t => (A,view (table t))) e,Nat.add_le_add_left h _,hb⟩

def tally (ε F : ℚ) (D : ℕ) (coin : Tape) :
    ℕ → Finset V → (J → V → ℚ) → ℚ → Finset V × ℕ × ℕ
  | 0,A,_,_ => (A,0,0)
  | k+1,A,u,b =>
    if 0 < mass A u then
      let z := stage G pair A u b ε F D (coin k)
      let y := tally ε F D coin k z.1.1 z.1.2 (4*b)
      (y.1,z.2.1+y.2.1,z.2.2+y.2.2)
    else (A,0,0)

theorem tally_spec (k : ℕ) (coin : Tape) :
    let z := tally G pair ε F D coin k U w B
    z.1 = loop G pair ε F D coin k U w B ∧
    z.2.1 ≤ k * pathsPer (Fintype.card V) (Fintype.card J) ∧
    z.2.2 ≤ k * testsPer (Fintype.card V) (Fintype.card J) D := by
  induction k generalizing U w B with
  | zero => simp [tally,loop]
  | succ k ih =>
    rw [tally,loop]
    by_cases e : 0 < mass U w
    · obtain ⟨ha,hb,hc⟩ := stage_spec G pair U w B ε F D (coin k)
      let y := one G pair U w B ε F D (coin k)
      obtain ⟨he,hf,hg⟩ := ih y.1 y.2 (4*B)
      simp only [e,↓reduceIte,ha,Nat.succ_mul k]
      exact ⟨he,(Nat.add_le_add hb hf).trans_eq (Nat.add_comm ..),
        (Nat.add_le_add hc hg).trans_eq (Nat.add_comm ..)⟩
    simp [e]

end Directed.Cost
