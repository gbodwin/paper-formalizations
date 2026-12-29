import Spanning.Labels
import Spanning.Index

/-! Component member lists. New heads are created only for the moved
block. The old target list is shared as a tail. No scan of an inactive
target block occurs in this update. -/
namespace Spanning.Sampling
open Finset State
variable {V : Type} [DecidableEq V] [Fintype V]

structure Row (V : Type) where
  members : List V
  count : ℕ

def Named (s : State V) (a : V → Row V) :=
  ∀ x, let r := a (s.label x)
       r.members.Nodup ∧ r.members.toFinset = s.block x ∧ r.count = r.members.length

def single (x : V) : Row V := ⟨[x],1⟩

theorem single_named : Named (start : State V) single := by
  intro x
  refine ⟨by simp [single],?_,rfl⟩
  ext y
  rw [mem_block]
  simp [single,start]

def prepend (xs : List V) (r : Row V) : Row V × ℕ :=
  match xs with
  | [] => (r,0)
  | x::tail =>
    let p := prepend tail r
    (⟨x::p.1.members,p.1.count+1⟩,p.2+1)

omit [DecidableEq V] [Fintype V] in
theorem prepend_spec (xs : List V) (r : Row V) :
    prepend xs r = (⟨xs ++ r.members,r.count + xs.length⟩,xs.length) := by
  induction xs with
  | nil => simp [prepend]
  | cons x xs ih => simp [prepend,ih,Nat.add_assoc]

def newRows (s : State V) (a : V → Row V) (u v : V) (i : V) :=
  if i = s.label v then (prepend (a (s.label u)).members (a i)).1 else a i

def redirect (s : State V) (e : V × V) (u v : V) : State V :=
  ⟨insert e s.saved,fun x => if s.label x = s.label u then s.label v else s.label x⟩

variable {s : State V} {a : V → Row V} {u v : V} {e : V × V}

theorem Named.size (ok : Named s a) (x : V) :
    (a (s.label x)).count = s.mass x := by
  obtain ⟨nd,eq,c⟩ := ok x
  rw [c,mass,← eq,List.toFinset_card_of_nodup nd]

theorem Named.separate (ok : Named s a) (ne : s.label u ≠ s.label v) :
    List.Disjoint (a (s.label u)).members (a (s.label v)).members := by
  intro x h1 h2
  have a1 := List.mem_toFinset.mpr h1
  have a2 := List.mem_toFinset.mpr h2
  rw [(ok u).2.1] at a1
  rw [(ok v).2.1] at a2
  exact ne ((mem_block.mp a1).symm.trans (mem_block.mp a2))

theorem Named.rebuild (ok : Named s a) (ne : s.label u ≠ s.label v) (e : V × V) :
    Named (redirect s e u v) (newRows s a u v) := by
  intro x
  dsimp only
  by_cases affected : s.label x = s.label u ∨ s.label x = s.label v
  · have lab : (redirect s e u v).label x = s.label v := by
      rcases affected with h|h <;> simp [redirect,h]
    have members : (redirect s e u v).block x = s.block u ∪ s.block v := by
      ext y
      rw [mem_block,lab,mem_union,mem_block,mem_block]
      simp only [redirect]
      split_ifs <;> grind
    rw [lab,members,newRows,ite_eq_left rfl,prepend_spec]
    obtain ⟨nd1,eq1,_⟩ := ok u
    obtain ⟨nd2,eq2,len⟩ := ok v
    exact ⟨List.nodup_append.mpr ⟨nd1,nd2,fun _ hx _ hy e => ok.separate ne hx (e.symm ▸ hy)⟩,
      by simp [eq1,eq2],by simp [len,Nat.add_comm]⟩
  · obtain ⟨au,av⟩ := not_or.mp affected
    have lab : (redirect s e u v).label x = s.label x := ite_eq_right au
    have members : (redirect s e u v).block x = s.block x := by
      ext y
      rw [mem_block,lab,mem_block]
      simp only [redirect]
      split_ifs <;> grind
    rw [lab,members,newRows,ite_eq_right av]
    exact ok x

end Spanning.Sampling
