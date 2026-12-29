import Outer.Cells
namespace Directed.Outer
open Ram Weighted Finset
variable {I X Y : Type}

structure Batch (X : Type) where
  plan : Plan X
  extra : ℕ

def Batch.pure (x : X) : Batch X := ⟨.pure x,0⟩
def Batch.add (b : Batch X) (k : ℕ) : Batch X := ⟨b.plan,k+b.extra⟩
def Batch.pull (b : Batch X) (k : ℕ) (f : X → Y) : Batch Y :=
  ⟨⟨b.plan.order,fun t => let a := b.plan.run t; (f a.1,a.2)⟩,k+b.extra⟩

def Refines (b : Batch X) (p : Plan X) (B : ℕ) := b.plan = p ∧ b.extra ≤ B

theorem Refines.pull {b : Batch X} {p : Plan X} {B k K : ℕ}
    (h : Refines b p B) (f : X → Y) (hk : k ≤ K) :
    Refines (b.pull k f) (p.map f) (K+B) :=
  ⟨congrArg (fun z : Plan X => z.map f) h.1,Nat.add_le_add hk h.2⟩

theorem Refines.add {b : Batch X} {p : Plan X} {B k K : ℕ}
    (h : Refines b p B) (hk : k ≤ K) :
    Refines (b.add k) p (K+B) := ⟨h.1,Nat.add_le_add hk h.2⟩

def sweep (n b : ℕ) := 1+n*(b+7)
def indexFee (n : ℕ) := sweep n (16+sweep n 12)
def selectFee (n m : ℕ) := sweep n (8+sweep m 10)
def lookup (n : ℕ) := 1+5*n
def layer (n b : ℕ) := indexFee n + sweep n b + 12

theorem same {H G : I → I → Prop} [DecidableRel H] [DecidableRel G]
    (next : (R : I → I → Prop) → [DecidableRel R] → X) (e : H = G) :
    next H = next G := by
  subst H
  exact congrArg (@next G) (Subsingleton.elim _ _)

def Batch.execute (b : Batch X) (t : List Bool) : Paid X :=
  let r := b.plan.run t
  (r.1,b.extra+(1+cellFee b.plan.order)*r.2)
def total (h C B : ℕ) := B + (1+cellFee h)*(base h+(C+1)*slope h)

theorem finish {b : Batch X} {p : Plan X} {B n C h : ℕ} {v q : X → Prop}
    (r : Refines b p B) (g : Good C n (Weighted.bound n) p v q) (s : Weighted.bound n ≤ h) :
    Good C n (Weighted.bound n) b.plan v q ∧
    b.plan.bits C ≤ Serial.tapeBound h C ∧
    (∀ t, (b.execute t).1 = (p.run t).1) ∧
    ∀ t, t.length = b.plan.bits C → (b.execute t).2 ≤ total h C B := by
  rw [←r.1] at g
  have o := g.room.trans s
  refine ⟨g,g.size.trans (tape_mono o C),fun t => by simp [Batch.execute,r.1],?_⟩
  intro t l
  have a := (g.fee t l).trans ((fee_mono o C).trans_eq (expanded _ _))
  exact Nat.add_le_add r.2 (Nat.mul_le_mul (by unfold cellFee; gcongr) a)
end Directed.Outer

