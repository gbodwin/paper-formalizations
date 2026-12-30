import OnlineCompel
set_option autoImplicit false
namespace Bridge.Clean.Distance.Online
open scoped Classical
open Hop
variable {V P R : Type} {G H B F : List (V × V)} {x y z a b : V} {vs l t : List V}
variable {i j k n p T m : Nat} {e : V × V} {w : List (V × V)}
variable {E : Edge P V} {A : P → P → Prop} {s : Rows P V} {ps : List P} {r q : P}
variable {J : Edge Nat V} {S : Rows Nat V}

theorem arrange (o : Strict A) (ps : List P) (nd : ps.Nodup) :
    ∃ l, List.Perm l ps ∧ l.Pairwise A := by
  let f := fun a b => decide (a=b ∨ A a b)
  have link : ∀ a b, f a b = true ↔ a=b ∨ A a b := by simp [f]
  have tr : ∀ a b c, f a b=true → f b c=true → f a c=true := by
    intro a b c x y
    rw [link] at x y ⊢
    rcases x with rfl|i
    · exact y
    rcases y with rfl|j
    · exact .inr i
    exact .inr (o.trans _ _ _ i j)
  have tot : ∀ a b, (f a b || f b a)=true := by
    intro a b
    rw [Bool.or_eq_true,link,link]
    by_cases k : a=b
    · exact .inl (.inl k)
    exact (o.total a b k).imp Or.inr Or.inr
  have e := List.mergeSort_perm ps f
  have g := List.pairwise_mergeSort tr tot ps
  exact ⟨_,e,(g.and (e.nodup_iff.mpr nd)).imp (fun h => ((link _ _).mp h.1).resolve_left h.2)⟩

theorem ascending (l : List V) (f : V → Nat) (nd : l.Nodup)
    (inj : ∀ x∈l,∀ y∈l,f x=f y→x=y) :
    ∃ t : List V, t.Perm l ∧ t.Pairwise (fun a b => f a<f b) := by
  let g := fun a b => decide (f a≤f b)
  have tr : ∀ a b c, g a b=true → g b c=true → g a c=true := by
    simp only [g,decide_eq_true_eq];exact fun _ _ _ => Nat.le_trans
  have tot : ∀ a b, (g a b || g b a)=true := by
    simp only [g,Bool.or_eq_true,decide_eq_true_eq];exact fun _ _ => Nat.le_total _ _
  have e := List.mergeSort_perm l g
  have h := List.pairwise_mergeSort tr tot l
  refine ⟨_,e,(h.and (e.nodup_iff.mpr nd)).imp_of_mem ?_⟩
  intro x y a b w
  exact Nat.lt_of_le_of_ne (of_decide_eq_true w.1)
    (fun d => w.2 (inj _ (e.mem_iff.mp a) _ (e.mem_iff.mp b) d))

theorem headOrder {R : V → V → Prop} (h : l.Pairwise R) (a : Front l x y) : R x y := by
  induction l with
  | nil => cases a
  | cons z l ih =>
    obtain ⟨p,q⟩ := List.pairwise_cons.mp h
    rcases a with ⟨rfl,b⟩|b
    · exact p _ b
    exact ih q b

end Bridge.Clean.Distance.Online
