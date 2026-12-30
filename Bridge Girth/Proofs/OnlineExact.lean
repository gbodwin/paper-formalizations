import OnlineForce
set_option autoImplicit false
namespace Bridge.Clean.Distance.Online
open scoped Classical
open Hop
variable {V P R : Type} {G H B F : List (V × V)} {x y z a b : V} {vs l t : List V}
variable {i j k n p T m : Nat} {e : V × V} {w : List (V × V)}
variable {E : Edge P V} {A : P → P → Prop} {s : Rows P V} {ps : List P} {r q : P}
variable {J : Edge Nat V} {S : Rows Nat V}
open Dye
variable {rs : List P}

theorem replay (d : Data E s ps vs) (o : Strict A) (sep : Separated E A)
    (a : vs≠[]) : Force vs (s.length-ps.length) ps.length [] [] := by
  obtain ⟨l,h,b⟩ := arrange o ps d.labels
  have z := Time.Trace.flatten s Prod.fst l (h.nodup_iff.mpr d.labels)
    (fun e m => h.mem_iff.mpr (d.row e m)) (fun _ => 1)
  simp only [const,Nat.mul_one] at z
  have ineq := mon (s:=l) (f:=mass s Prod.fst) (g:=fun r => mass s Prod.fst r - 1 + 1) (fun _ _ => by omega)
  rw [add,const,Nat.mul_one,←z] at ineq
  rw [←h.length_eq]
  exact march d sep a b (by simp [SeenBy]) (List.Subset.refl _) List.nodup_nil
    List.nodup_nil (by simp [Within]) (by rw [List.length_nil,Nat.zero_add];omega)

theorem exactGame (d : vs.Nodup) (a : vs≠[]) :
    Win vs k p [] [] ↔ Bound vs p k := by
  refine ⟨fun win => ?_,sufficesBound d⟩
  intro P E A s ps data o sep eq
  subst p
  have h := contest (replay data o sep a) win
  omega

def Attains (vs : List V) (p T : Nat) :=
  ∃ (P : Type) (E : Edge P V) (A : P → P → Prop) (s : Rows P V) (ps : List P),
    Data E s ps vs ∧ Strict A ∧ Separated E A ∧ ps.length=p ∧ s.length=T

theorem attain (h : Book vs i B) : Attains vs i (B.length+i) := by
  obtain ⟨_,E,S,d,b,_,c⟩ := h
  exact ⟨_,E,_,_,_,d,strict,b,List.length_range,c⟩

theorem stepMax (h : Book vs i B) (b : B⊆G) (no : ∀ F, Book vs (i+p) F → F.length≤k)
    : Win vs k p G B := by
  induction p generalizing i G B with
  | zero => exact no _ h
  | succ p ih =>
    intro F x y o
    obtain ⟨H,r,m⟩ := smallReply o b
    refine ⟨H,r,ih (h.record o r m) r.legal ?_⟩
    rwa [show i+1+p=i+(p+1) by omega]

end Bridge.Clean.Distance.Online
