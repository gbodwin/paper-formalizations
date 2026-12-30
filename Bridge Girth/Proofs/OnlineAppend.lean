import OnlineRecord
set_option autoImplicit false
namespace Bridge.Clean.Distance.Online
open scoped Classical
open Hop
variable {V P R : Type} {G H B F : List (V × V)} {x y z a b : V} {vs l t : List V}
variable {i j k n p T m : Nat} {e : V × V} {w : List (V × V)}
variable {E : Edge P V} {A : P → P → Prop} {s : Rows P V} {ps : List P} {r q : P}
variable {J : Edge Nat V} {S : Rows Nat V}

abbrev earlier (i j : Nat) := i<j

theorem strict : Strict earlier :=
  ⟨Nat.lt_irrefl,fun _ _ _ => Nat.lt_trans,fun _ _ => Nat.lt_or_gt_of_ne⟩

def next (J : Edge Nat V) (i : Nat) (l : List V) : Edge Nat V :=
  fun q x y => (q=i ∧ Front l x y) ∨ J q x y

def extend (S : Rows Nat V) (i : Nat) (l : List V) := l.map (Prod.mk i) ++ S

theorem member : inc (extend S i l) j x ↔ (j=i ∧ x∈l) ∨ inc S j x := by
  simp [extend,inc,eq_comm]; exact or_congr and_comm Iff.rfl

theorem below (d : Data J S (List.range i) vs) (a : inc S j x) : j<i :=
  List.mem_range.mp (d.row _ a)

theorem nextSystem (d : Data J S (List.range i) vs) (h : Clear B l) :
    System (next J i l) (inc (extend S i l)) := by
  have low : ∀ {j x y}, J j x y → j<i := fun a => below d (d.sys.support a).1
  constructor
  · rintro j x (⟨_,b⟩|b)
    · exact h b (stay _ _)
    exact d.sys.irr b
  · rintro j x y z (⟨rfl,a⟩|a) (⟨e,b⟩|b)
    · exact .inl ⟨rfl,h.trans a b⟩
    · exact False.elim (Nat.lt_irrefl _ (low b))
    · exact False.elim ((Nat.ne_of_lt (low a)) e)
    exact .inr (d.sys.trans a b)
  · rintro j x y (⟨e,a⟩|a)
    · exact ⟨member.mpr (.inl ⟨e,(both a).1⟩),member.mpr (.inl ⟨e,(both a).2⟩)⟩
    exact ⟨member.mpr (.inr (d.sys.support a).1),member.mpr (.inr (d.sys.support a).2)⟩
  · intro j x y p q n
    rcases member.mp p with ⟨rfl,a⟩|a <;> rcases member.mp q with ⟨e,b⟩|b
    · exact (orderedPair a b n).imp (fun m => .inl ⟨rfl,m⟩) (fun m => .inl ⟨rfl,m⟩)
    · exact False.elim (Nat.lt_irrefl _ (below d b))
    · exact False.elim ((Nat.ne_of_lt (below d a)) e)
    exact (d.sys.total a b n).imp Or.inr Or.inr

end Bridge.Clean.Distance.Online
