import Repair.Shift
namespace Directed.Difference
open Finset
variable {V : Type} [LinearOrder V] [Fintype V] {c : V → V → ℚ} {d : V → ℚ}

def optimize (c : V → V → ℚ) (d : V → ℚ) : Arcs V → ((V → ℚ) × Arcs V)
  | [] => (d,[])
  | (a,b)::l =>
    let z := optimize c d l
    let y := grow c z.2 a b (Fintype.card V) z.1
    let path := (route c y z.2 a b).getD []
    (y,walk c y b a path z.2)

theorem sound (fit : Fits c d) (l : Arcs V) :
    let z := optimize c d l
    Fits c z.1 ∧ Tight c z.1 z.2 ∧
      (∀ x, score z.2 x = score l x) ∧
      z.2.length ≤ l.length*(Fintype.card V + 1) := by
  induction l with
  | nil => exact ⟨fit,by simp [optimize,Tight],fun _ => rfl,by simp [optimize]⟩
  | cons e l ih =>
    obtain ⟨a,b⟩ := e
    obtain ⟨u,v,eq,len⟩ := ih
    obtain ⟨g,h,m⟩ := grown (a:=a) (b:=b) u v (Fintype.card V) (Nat.le_add_right ..)
    obtain ⟨t,p⟩ := Option.isSome_iff_exists.mp (mem_filter.mp m).2
    obtain ⟨q,n,w⟩ := traced p
    obtain ⟨s,r,f⟩ := walked h q n
    simp only [optimize,p,Option.getD_some,List.length_cons,Nat.succ_mul]
    refine ⟨g,s,fun x => ?_,by omega⟩
    rw [r,eq]
    simp [score,add_comm]

theorem optimal (fit : Fits c d) (l : Arcs V) :
    let y := (optimize c d l).1
    Fits c y ∧ ∀ x, Fits c x → score l x ≤ score l y := by
  obtain ⟨u,v,h,_⟩ := sound fit l
  refine ⟨u,fun x f => ?_⟩
  rw [← h,← h (optimize c d l).1]
  exact bound v f

/-- A structural count of shortest path queries. Each reach table uses one
query per node. The final path for augmentation is one additional query. -/
def stages (c : V → V → ℚ) (D : Arcs V) (a b : V) : ℕ → (V → ℚ) → ℕ
  | 0,_ => 0
  | k+1,x =>
    let S := reach c x D a
    Fintype.card V + if b ∈ S then 0 else stages c D a b k (shift c x S)

theorem stage_bound (D : Arcs V) (a b : V) (k : ℕ) :
    stages c D a b k d ≤ k * Fintype.card V := by
  induction k generalizing d with
  | zero => simp [stages]
  | succ k ih =>
    rw [stages,Nat.succ_mul,add_comm]
    apply Nat.add_le_add_right
    split
    · exact Nat.zero_le _
    exact ih

def queries (c : V → V → ℚ) (d : V → ℚ) : Arcs V → ℕ
  | [] => 0
  | (a,b)::l =>
    let z := optimize c d l
    queries c d l + stages c z.2 a b (Fintype.card V) z.1 + 1

theorem queries_bound (l : Arcs V) :
    queries c d l ≤ l.length * ((Fintype.card V)^2+1) := by
  induction l with
  | nil => simp [queries]
  | cons e l ih =>
    obtain ⟨a,b⟩ := e
    rw [queries,List.length_cons,Nat.succ_mul,← add_assoc]
    gcongr
    rw [sq]
    exact stage_bound ..
end Directed.Difference
