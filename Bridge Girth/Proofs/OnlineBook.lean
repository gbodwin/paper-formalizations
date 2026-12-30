import OnlinePrior
set_option autoImplicit false
namespace Bridge.Clean.Distance.Online
open scoped Classical
open Hop
variable {V P R : Type} {G H B F : List (V × V)} {x y z a b : V} {vs l t : List V}
variable {i j k n p T m : Nat} {e : V × V} {w : List (V × V)}
variable {E : Edge P V} {A : P → P → Prop} {s : Rows P V} {ps : List P} {r q : P}
variable {J : Edge Nat V} {S : Rows Nat V}

def Book (vs : List V) (i : Nat) (B : List (V × V)) :=
  B.Nodup ∧ ∃ J S, Data J S (List.range i) vs ∧ Separated J earlier ∧
    Paid B J ∧ S.length = B.length+i

theorem blank (h : vs.Nodup) : Book vs 0 [] := by
  refine ⟨List.nodup_nil,fun _ _ _ => False,[],?_,fun _ _ _ e => e.elim,fun _ _ _ e => e.elim,rfl⟩
  constructor
  · exact ⟨fun a => a,fun a _ => a,fun a => a.elim,fun a => by simp [inc] at a⟩
  · exact List.nodup_nil
  · exact List.nodup_range
  · exact h
  · simp
  · simp

theorem Book.record (h : Book vs i B) (o : Offer vs G F x y)
    (a : Reply F B H x y) (m : Small B H x y) : Book vs (i+1) H := by
  obtain ⟨b,J,S,d,j,z,r⟩ := h
  obtain ⟨w,k⟩ := choose B a.done
  have f := k.1.inside (fun e t => o.inside e (a.legal t)) o.start
  refine ⟨a.nd,_,_,nextData d (clear k) f,nextSep d z (clear k) j,?_,?_⟩
  · rintro q u v (⟨_,c⟩|c)
    · exact k.1.serve a.keep c
    exact (z c).grow a.keep
  · simp only [extend,List.length_append,List.length_map,List.length_cons,added b a k m,r]
    omega

def Bound (vs : List V) (p k : Nat) :=
  ∀ {P : Type} {E : Edge P V} {A : P → P → Prop} {s : Rows P V} {ps : List P},
    Data E s ps vs → Strict A → Separated E A → ps.length=p → s.length≤k+p

theorem Book.limit (h : Book vs i B) (b : Bound vs i k) : B.length≤k := by
  obtain ⟨_,_,_,d,j,_,r⟩ := h
  have := b d strict j List.length_range
  omega

theorem ordered (max : Maximum true vs.length p p T) : Bound vs p (T-p) := by
  intro P E A s ps d o f u
  have := max.2 _ ⟨P,V,E,A,s,ps,vs,o,d,sepFree f,u,rfl,rfl⟩
  omega

end Bridge.Clean.Distance.Online
