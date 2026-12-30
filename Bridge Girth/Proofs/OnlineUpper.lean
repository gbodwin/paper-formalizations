import OnlineBook
set_option autoImplicit false
namespace Bridge.Clean.Distance.Online
open scoped Classical
open Hop
variable {V P R : Type} {G H B F : List (V × V)} {x y z a b : V} {vs l t : List V}
variable {i j k n p T m : Nat} {e : V × V} {w : List (V × V)}
variable {E : Edge P V} {A : P → P → Prop} {s : Rows P V} {ps : List P} {r q : P}
variable {J : Edge Nat V} {S : Rows Nat V}

def AnySmall (vs : List V) (k : Nat) : Nat → List (V × V) → List (V × V) → Prop
  | 0,_,B => B.length≤k
  | p+1,G,B => ∀ F x y, Offer vs G F x y →
      ∀ H, Reply F B H x y → Small B H x y → AnySmall vs k p F H

theorem allSmall (h : Book vs i B) (b : Bound vs (i+p) k) :
    AnySmall vs k p G B := by
  induction p generalizing G B i with
  | zero => exact h.limit b
  | succ p ih =>
    intro F x y o H a m
    apply ih (h.record o a m)
    rwa [show i+1+p=i+(p+1) by omega]

theorem strategy (h : AnySmall vs k p G B) (a : B⊆G) : Win vs k p G B := by
  induction p generalizing G B with
  | zero => exact h
  | succ p ih =>
    intro F x y o
    obtain ⟨H,r,m⟩ := smallReply o a
    exact ⟨_,r,ih (h F x y o H r m) r.legal⟩

theorem sufficesBound (d : vs.Nodup) (b : Bound vs p k) : Win vs k p [] [] := by
  apply strategy _ (List.Subset.refl _)
  exact allSmall (blank d) (by simpa)

theorem lemma46 (d : vs.Nodup) (u : Maximum true vs.length p p T) :
    AnySmall vs (T-p) p [] [] ∧ Win vs (T-p) p [] [] :=
  ⟨allSmall (blank d) (by rw [Nat.zero_add];exact ordered u),sufficesBound d (ordered u)⟩

theorem existsRP (d : vs.Nodup) (p : Nat) : ∃ k, RP vs p k := by
  apply leastSize (fun k => Win vs k p [] []) (p*vs.length)
  apply sufficesBound d
  intro P E A s ps t _ _ e
  exact Nat.le_trans t.area (by rw [e];omega)

theorem transfer {c : Scale R} (u : DenseScale c) (d : vs.Nodup) (hn : 0<vs.length)
    (dp : DP c (attained c) vs.length p k) (fit : p≤vs.length*vs.length) :
    Win vs k p [] [] := by
  apply sufficesBound d
  intro P E A s ps t o b e
  simpa only [e] using Link.separated u dp fit hn (Nat.le_of_eq e) t o b

end Bridge.Clean.Distance.Online
