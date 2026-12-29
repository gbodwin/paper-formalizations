prelude
import Optimal39

namespace Separate55
open JointCover Fabric Cheapest39
variable {V E : Type} {g : E → V × V} {G p : List E} {k D : Nat} {a : V × V}

def Simple (g : E → V × V) (a : V × V) (p : List E) :=
  p.Nodup ∧ ∀ q, Trail g a.1 a.2 q → q ⊆ p → p.length ≤ q.length

def cost (w : E → Nat) (m : Nat) (e : E) := w e * (m+1) + 1

theorem value (p : List E) (w : E → Nat) (m : Nat) :
    mass p (cost w m) = mass p w * (m+1) + p.length := by
  unfold cost
  rw [mplus,mscale,mconst,Nat.mul_one]

variable [DecidableEq V] [DecidableEq E]

omit [DecidableEq V] in
theorem tight {w : E → Nat} (hp : Connects g G k a p)
    (h : ∀ q, Connects g G k a q → mass p (cost w G.length) ≤ mass q (cost w G.length)) :
    Simple g a p := by
  have small (q : List E) (t : Trail g a.1 a.2 q) (n : q.Nodup) (s : q ⊆ p) :
      p.length ≤ q.length := by
    apply Nat.le_of_not_gt
    intro less
    have cmp := h q ⟨t,Nat.le_trans (Nat.le_of_lt less) hp.2.1,fun _ m => hp.2.2 _ (s m)⟩
    have m := charge (fun _ he => s he) (oneHit n) w
    rw [Nat.mul_one] at m
    rw [value,value] at cmp
    have := Nat.mul_le_mul_right (G.length+1) m
    omega
  obtain ⟨q,t,n,s,_⟩ := Rounding.trim hp.1
  refine ⟨Cheapest39.full n s (small q t n s),?_⟩
  intro r tr sr
  obtain ⟨v,tv,nv,sv,l⟩ := Rounding.trim tr
  exact Nat.le_trans (small v tv nv (fun _ h => sr (sv h))) l

def find (g : E → V × V) (G : List E) (k : Nat) (a : V × V) (w : E → Nat) :=
  let z := cost w G.length
  best z a.2 (table g G z a.1 (min k G.length))

def violates (g : E → V × V) (G : List E) (k : Nat) (a : V × V) (w : E → Nat) (D : Nat) :=
  (find g G k a w).filter fun p => decide (mass p w < D)

def bad (g : E → V × V) (G : List E) (k : Nat) (a : V × V) (w : E → Nat) (D : Nat) (p : List E) :=
  Connects g G k a p ∧ Simple g a p ∧ mass p w < D

theorem valid {w : E → Nat} (h : violates g G k a w D = some p) :
    bad g G k a w D p := by
  obtain ⟨m,b⟩ := Option.filter_eq_some_iff.mp h
  let L := min k G.length
  let z := cost w G.length
  have hq : Connects g G L a p := sound g G z a.1 L _ (Cheapest39.select m)
  refine ⟨⟨hq.1,Nat.le_trans hq.2.1 (Nat.min_le_left _ _),hq.2.2⟩,tight (w:=w) hq ?_,of_decide_eq_true b⟩
  intro q hq'
  have v := (optimum hq' z).2
  change best z a.2 (table g G z a.1 L) = some p at m
  rw [path,m] at v
  exact v

omit [DecidableEq E] in
theorem detect {w : E → Nat} (h : bad g G k a w D p) :
    ∃ q, violates g G k a w D = some q := by
  obtain ⟨⟨t,l,s⟩,⟨n,_⟩,lo⟩ := h
  let z := cost w G.length
  let L := min k G.length
  have len := n.length_le_of_subset (show p ⊆ G from fun _ => s _)
  have c : Connects g G L a p := ⟨t,Nat.le_min.mpr ⟨l,len⟩,s⟩
  have cmp := (optimum c z).2
  have hz (i : Nat) : (a.1,([] : List E)) ∈ table g G z a.1 i := by
    cases i <;> simp [table,step]
  obtain ⟨r,hr,_⟩ := (more t s a.1 z).1 _ _ (hz (L-p.length))
  rw [Nat.sub_add_cancel c.2.1] at hr
  obtain ⟨q,hq,_⟩ := cheapest z hr
  rw [path,hq] at cmp
  change mass q (cost w G.length) ≤ mass p (cost w G.length) at cmp
  rw [value,value] at cmp
  have lq : mass q w < D := by
    apply Nat.lt_of_not_ge
    intro d
    have m := Nat.mul_le_mul_right (G.length+1) (show mass p w + 1≤mass q w by omega)
    rw [Nat.add_mul,Nat.one_mul] at m
    omega
  exact ⟨q,Option.filter_eq_some_iff.mpr ⟨hq,decide_eq_true lq⟩⟩
end Separate55
