prelude
import Tickets35
namespace Appendix
open JointCover Host Fabric Tickets
variable {A E V : Type}

def jobs (xs : List A) (D : A → Nat) : List (A × Nat) :=
  xs.flatMap (fun a => (List.range (D a)).map (Prod.mk a))

variable {xs : List A} {D : A → Nat}

theorem tagged {z : A × Nat} : z ∈ jobs xs D ↔ z.1 ∈ xs ∧ z.2 < D z.1 := by
  unfold jobs
  cases z
  simp

theorem unique (nd : xs.Nodup) : (jobs xs D).Nodup := by
  induction xs with
  | nil => simp [jobs]
  | cons x xs ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp nd
    rw [jobs,List.flatMap_cons,List.nodup_append]
    refine ⟨?_,ih hn,?_⟩
    · rw [List.Nodup,List.pairwise_map]
      exact List.Pairwise.imp (fun h e => h (congrArg Prod.snd e)) List.nodup_range
    · intro a ha b hb eq
      obtain ⟨i,_,hi⟩ := List.mem_map.mp ha
      exact hx (show x ∈ xs from (tagged.mp (show (x,i) ∈ jobs xs D from (hi.trans eq).symm ▸ hb)).1)

theorem splitSum (xs : List A) (D w : A → Nat) :
    mass (jobs xs D) (fun z => w z.1) = mass xs (fun a => D a * w a) := by
  simp only [jobs,mjoin,mapMass,mconst,List.length_range]

/-- Integer path tickets with common unit 1/B after decomposition.
M is a positive bound on the total demand, e.g. m n c in the paper. -/
structure Supply [DecidableEq E] (ends : A → V × V) (phys : E → V × V)
    (xs : List A) (D : A → Nat) (G : List E) (L c M B : Nat)
    (p : A → List (List E)) : Prop where
  labels : xs.Nodup
  active : ∀ a ∈ xs, 0 < D a
  denom : 0 < B
  bound : 0 < M
  size : mass xs D ≤ M
  limit : ∀ a ∈ xs, (p a).length ≤ D a * B
  approx : 100*M * (mass xs D * B) ≤ (100*M+1) * mass xs (fun a => (p a).length)
  short : ∀ a ∈ xs, ∀ r ∈ p a, Connects phys G L (ends a) r
  once : ∀ a ∈ xs, ∀ r ∈ p a, r.Nodup
  capacity : ∀ e ∈ G, mass xs (fun a => mass (p a) (fun r => mass r (hit e))) ≤ c * B

def loss (p : A → List (List E)) (D : A → Nat) (B : Nat) (a : A) :=
  D a * B - (p a).length

variable [DecidableEq E] {ends : A → V × V} {phys : E → V × V}
  {G : List E} {L c M B : Nat} {p : A → List (List E)}
  (h : Supply ends phys xs D G L c M B p)
include h

theorem book : mass xs (fun a => (p a).length) + mass xs (loss p D B) = mass xs D * B := by
  rw [← mplus,← mscale]
  exact list_congr fun a ha => Nat.add_sub_of_le (h.limit a ha)

theorem missing : 100 * mass xs (loss p D B) ≤ B := by
  have H := h.approx
  rw [← book h,Nat.mul_add,Nat.add_mul (100*M) 1 (mass xs (fun a => (p a).length)),Nat.one_mul] at H
  have hu := Nat.mul_le_mul_right B h.size
  rw [← book h] at hu
  apply Nat.le_of_mul_le_mul_left _ h.bound
  rw [← Nat.mul_assoc,Nat.mul_comm M 100]
  omega

theorem live : ∀ a ∈ xs, 0 < (p a).length := by
  intro a ha
  have hu := Nat.le_trans (Nat.mul_le_mul_left 100 (summand ha (loss p D B))) (missing h)
  have ht := Nat.le_mul_of_pos_left B (h.active a ha)
  have hb := h.denom
  unfold loss at hu
  omega

end Appendix
