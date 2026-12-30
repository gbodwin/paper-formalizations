import LPIsolates
set_option autoImplicit false
namespace Bridge.Clean.LP
open Std Lean.Grind
open OrderedRing
open scoped Classical
variable {R X : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
    {a b B : R} {xs : List X} {x : X}
attribute [local instance] Semiring.natCast Ring.intCast
variable {u : Env X R} {f g : Form X R} {fs : List (Form X R)}
open Network Node Dye
variable {P V W : Type} {G : Node P V W → Node P V W → Prop} {ds : List P}
    {key : X → P × List (Link P V W)} {l z : List X} {rs : List P} {K : Nat}

variable {n T N t price : Nat}

def Multi (R : Type) [Field R] [LE R] (n K : Nat) :=
  ∀ {P V W : Type} {G : Node P V W → Node P V W → Prop} {ds : List P},
    Exact G (Term ds) n → ds.Nodup → 0<ds.length → (∀ r∈ds, reaches G [] r) →
    ∃ C, (∀ r∈ds, ¬reaches G C r) ∧ Nonempty (Witness R G ds false C.length K)

def Concurrent (R : Type) [Field R] [LE R] (n K : Nat) :=
  ∀ {P V W : Type} {G : Node P V W → Node P V W → Prop} {ds : List P},
    Exact G (Term ds) n → ds.Nodup → 0<ds.length → (∀ r∈ds, reaches G [] r) →
    ∃ C, count ds (reaches G C)<ds.length ∧
      Nonempty (Witness R G ds true C.length (K*(ds.length-count ds (reaches G C))))

theorem multi (h : Multi R T K) : MCG T K := by
  intro P V W G ds N t price g
  obtain ⟨C,i,⟨w⟩⟩ := h (support g) g.unique g.positive g.serves
  obtain ⟨F,b,_,s,_,a⟩ := integral w
  exact ⟨C,F,b,i,s,a⟩

theorem concurrentCut (h : Concurrent R T K) : SCG T K := by
  intro P V W G ds N t price g
  obtain ⟨C,i,⟨w⟩⟩ := h (support g) g.unique g.positive g.serves
  obtain ⟨F,b,j,s,l,a⟩ := integral w
  exact ⟨C,F,b,j,i,s,l rfl,by rw [Nat.mul_right_comm K j];exact a⟩

theorem full (pn : 0<n) (opt : Offline.Opt n n T) (pos : 0<K)
    (h : Multi R T K ∨ Concurrent R T K) :
    T ≤ 2^44 * (n*((n.log2+1)*K)) :=
  flowCut pn opt pos (h.imp multi concurrentCut)
end Bridge.Clean.LP
