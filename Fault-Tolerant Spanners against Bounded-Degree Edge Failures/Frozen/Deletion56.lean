prelude
import Sweep56
namespace Pure56
open JointCover Fabric Coordinate Moving Repair52 Prose51
variable {N h s k m p b T t W q D u x B r A : Nat} {G input K : Graph N}

def rate (N m p T : Nat) := demand (m*L N) (2^(p+1)) T
def denom (q t k h T : Nat) := q*(4*(t*length k h*(2*T)))

structure Tune (N W h s B : Nat) where
  m : Nat
  k : Nat
  p : Nat
  T : Nat
  t : Nat
  q : Nat
  growth : 4≤m
  depth : 0<k
  big : N≤m^k
  enough : N≤(2^(p+1))^T
  work : N*rate N m p T<2^t
  batches : W≤q*2^p
  pos : 0<s*h
  slack : 2*(2*T*length k h)≤s*h
  fee : denom q t k h T≤B

variable (z : Tune N W h s B)
def step (G : Graph N) :=
  tryCut G (deck G h z.growth z.depth z.big z.enough) (List.finRange _) z.k h z.t

def paid (G S : Graph N) :=
  Pay id G S (LocalGraph.vs N) (radius z.k h) z.k z.m (rate N z.m z.p z.T)

theorem trial (G : Graph N) :
    match step z G with
    | some S => paid z G S
    | none => Expands G W h s B := by
  have c := padded (G:=G) (h:=h) z.growth z.depth z.big z.enough
  have r := sweep c (by have := z.growth;omega : 0<z.m) z.depth z.big z.work
  unfold step
  split
  next S e => rw [e] at r;exact r
  next e =>
    rw [e] at r
    obtain ⟨a,b⟩ := r
    exact bins (Nat.two_pow_pos _) z.batches z.pos
      (universal c b (by rw [Nat.pow_succ,Nat.mul_two];exact Nat.le_refl _)) z.slack z.fee

def compute : Nat → Graph N → Graph N → Graph N × Graph N
  | 0,G,K => (K,G)
  | i+1,G,K =>
    match step z G with
    | some S => compute i (avoid G S) (K++S)
    | none => (K,G)

def cost := Host.allowance N (radius z.k h) z.k z.m (rate N z.m z.p z.T)
def correct (input : Graph N) (d : Graph N × Graph N) :=
  Host.Split input d.1 d.2 ∧ d.1.length≤cost z ∧ d.2 ⊆ input ∧ d.2.Nodup ∧
    Expands d.2 W h s B

theorem descend (i : Nat) (fuel : G.length<i) (nd : G.Nodup) (sub : G ⊆ input)
    (book : Book id input G K (LocalGraph.vs N) (radius z.k h) z.k z.m (rate N z.m z.p z.T)) :
    correct z input (compute z i G K) := by
  have pm : 0<z.m := by have := z.growth;omega
  induction i generalizing G K with
  | zero => omega
  | succ i ih =>
    have s := trial z G
    rw [compute]
    split
    next S e =>
      rw [e] at s
      change paid z G S at s
      have a := s.2.1
      exact ih (by omega) (nd.filter _) (List.Subset.trans List.filter_sublist.subset sub)
        (advance book s pm)
    next e =>
      rw [e] at s
      have l := Repair52.paid book pm
      rw [LocalGraph.size] at l
      exact ⟨book.1,l,sub,nd,s⟩

def splitGraph (input : Graph N) := compute z (input.length+1) input []

theorem physical (nd : input.Nodup) : correct z input (splitGraph z input) :=
  descend z _ (Nat.lt_succ_self _) nd (fun _ he => he) (Repair52.start ..)
end Pure56
