import PortBox
set_option autoImplicit false
open Hierarchy Hierarchy.Hop Hierarchy.Hop.Weighted Modular21
open scoped Classical
noncomputable section
namespace Ports
open Modular Layout
variable {l : ℕ} (F : Alphabet l)
def run (x : X F) (a : Letter F) (i : ℕ) : X F :=
  ⟨F.pos x.val a.val.val i,Nat.mod_lt _ (by have := x.isLt;omega)⟩

theorem beginRun (x : X F) (a : Letter F) : run F x a 0=x := by
  apply Fin.ext
  simp [run,Alphabet.pos,Nat.mod_eq_of_lt x.isLt]

theorem advance (x : X F) (a : Letter F) (i : ℕ) :
    run F x a (i+1) = add F (run F x a i) a := by
  apply Fin.ext
  simp only [run,add,Alphabet.pos,Nat.succ_mul,← Nat.add_assoc,Nat.mod_add_mod]

def ray (x : X F) (a : Letter F) : Ray := ⟨x.val,a.val.val⟩

theorem legal (x : X F) (a : Letter F) : Legal F.modulus l (ray F x a) :=
  ⟨x.isLt,F.positive _ a.property,F.bound _ a.property⟩

theorem recoverRay (hl : 2 ≤ l) {x y : X F} {a b : Letter F} (s : x=y)
    (e : run F x a l=run F y b l) : a=b := by
  have f := Modular.one (legal F x a) (legal F y b) (show 0<l by omega) le_rfl
    (show Modular.pos F.modulus (ray F x a) 0 = Modular.pos F.modulus (ray F y b) 0 from
      congrArg Fin.val ((beginRun F x a).trans (s.trans (beginRun F y b).symm))) (congrArg Fin.val e)
  exact Subtype.ext (Fin.ext (congrArg Ray.label f))

def path (q : Request F) (i : ℕ) : First F :=
  (⟨min i l,by omega⟩,run F q.1 q.2 i)

theorem pathEdge (q : Request F) {i : ℕ} (h : i<l) :
    (base F).edge (path F q i) (path F q (i+1)) :=
  ⟨by simp [path,min_eq_left h.le,min_eq_left (show i+1 ≤ l from h)],q.2,advance F _ _ i⟩

def ask (q : Request F) (b : Bool) : X F := if b then run F q.1 q.2 l else q.1
theorem askInj (hl : 2 ≤ l) : Function.Injective (ask F) := by
  intro q r e
  have s : q.1 = r.1 := congrFun e false
  exact Prod.ext s (recoverRay F hl s (congrFun e true))

variable {P Q : Type} (π : Letter F ≃ P) (f : Q → Bool → P)
abbrev Next (F : Alphabet l) (Q : Type) := Start F × Q

def lab (q : Next F Q) (b : Bool) := π.symm (f q.2 b)
def walk (q : Next F Q) (i : ℕ) : Site F :=
  (⟨min i (2*l),by omega⟩,run F q.1.1 (lab F π f q false) ((i+1)/2),
    run F q.1.2 (lab F π f q true) (i/2))
def askNext (q : Next F Q) (b : Bool) := (walk F π f q (if b then 2*l else 0)).2

def code (q : Next F Q) (b : Bool) := ray F (if b then q.1.2 else q.1.1) (lab F π f q b)

theorem start (q : Next F Q) : askNext F π f q false = q.1 := by
  simp [askNext,walk,beginRun]
theorem finish (q : Next F Q) : askNext F π f q true =
    (run F q.1.1 (lab F π f q false) l,run F q.1.2 (lab F π f q true) l) := by
  simp [askNext,walk,show (2*l+1)/2=l by omega,show 2*l/2=l by omega]

theorem restore (hf : Function.Injective f) {q r : Next F Q}
    (s : q.1=r.1) (a : lab F π f q false=lab F π f r false)
    (b : lab F π f q true=lab F π f r true) : q=r := by
  refine Prod.ext s (hf (funext fun t => ?_))
  cases t
  · exact π.symm.injective a
  exact π.symm.injective b

theorem injectCode (hf : Function.Injective f) : Function.Injective (code F π f) := by
  intro q r e
  have a := congrFun e false
  have b := congrFun e true
  exact restore F π f hf (Prod.ext (Fin.ext (congrArg Ray.start a)) (Fin.ext (congrArg Ray.start b)))
    (Subtype.ext (Fin.ext (congrArg Ray.label a))) (Subtype.ext (Fin.ext (congrArg Ray.label b)))

theorem injectNext (hl : 2 ≤ l) (hf : Function.Injective f) :
    Function.Injective (askNext F π f) := by
  intro q r e
  have s := congrFun e false
  have u := congrFun e true
  rw [start,start] at s
  rw [finish,finish] at u
  exact restore F π f hf s (recoverRay F hl (congrArg Prod.fst s) (Prod.mk.inj u).1)
    (recoverRay F hl (congrArg Prod.snd s) (Prod.mk.inj u).2)

theorem walkRow (q : Next F Q) {i : ℕ} (h : i ≤ 2*l) :
    (layout F π).row (walk F π f q i) = i := min_eq_left h

theorem walkEdge (q : Next F Q) {i : ℕ} (h : i<2*l) :
    (layout F π).arc (walk F π f q i) (walk F π f q (i+1)) (f q.2 (side i)) := by
  constructor
  · exact (walkRow F π f q h).trans (congrArg Nat.succ (walkRow F π f q h.le).symm)
  have r : (walk F π f q i).1.val = i := walkRow F π f q h.le
  rw [r]
  by_cases u : i%2=1
  · rw [show side i=true by simp [side,u]]
    exact Prod.ext (by change run F _ _ ((i+1+1)/2)=run F _ _ ((i+1)/2)
                       rw [show (i+1+1)/2=(i+1)/2 by omega])
      (by change run F _ _ ((i+1)/2)=add F (run F _ _ (i/2)) _
          rw [show (i+1)/2=i/2+1 by omega,advance];rfl)
  rw [show side i=false by simp [side,u]]
  exact Prod.ext (by change run F _ _ ((i+1+1)/2)=add F (run F _ _ ((i+1)/2)) _
                     rw [show (i+1+1)/2=(i+1)/2+1 by omega,advance];rfl)
    (by change run F _ _ ((i+1)/2)=run F _ _ (i/2)
        rw [show (i+1)/2=i/2 by omega])
end Ports
end
