import OffTriples
set_option autoImplicit false
namespace Bridge.Clean.Offline
open Hop Hop.Core Distance Distance.Online
open scoped Classical
variable {P V Q W : Type} {E : Edge P V} {F : Edge Q W} {A : P → P → Prop}
  {s : Rows P V} {ps : List P} {vs : List V} {n p T k : Nat}
variable {G H D : Arcs} {d e : Nat × Nat} {x y z a b : Nat} {l : Arcs}
variable {b m h : Nat} {X Y : Type}
namespace Oracle

/-- All words of length at most b. No prefix condition is imposed. -/
def words : Nat → List (List Bool)
| 0 => [[]]
| b+1 => [] :: ((words b).map (List.cons true) ++ (words b).map (List.cons false))

theorem wordsLen (b : Nat) : (words b).length + 1 = 2^(b+1) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    simp only [words,List.length_cons,List.length_append,List.length_map]
    rw [Nat.pow_succ,←ih]
    omega

theorem inWords {w : List Bool} : w ∈ words b ↔ w.length ≤ b := by
  induction b generalizing w with
  | zero => simp [words]
  | succ b ih =>
    cases w with
    | nil => simp [words]
    | cons x w => cases x <;> simp [words,ih]

theorem wordsND (b : Nat) : (words b).Nodup := by
  induction b with
  | zero => simp [words]
  | succ b ih =>
    rw [words,List.nodup_cons,List.nodup_append]
    refine ⟨by simp,mapDistinct ih (fun _ _ _ _ eq => (List.cons.inj eq).2),
      mapDistinct ih (fun _ _ _ _ eq => (List.cons.inj eq).2),?_⟩
    intro u i v j eq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp i
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp j
    cases eq

theorem determines {s u : List X} (nd : s.Nodup) (i : u.Sublist s)
    (P : X → Prop) (e : ∀ x∈s, x∈u ↔ P x) : u=select s P := by
  have b : select s P ⊆ u := fun {x} m => (e _ (sel.mp m).1).mpr (sel.mp m).2
  have c : select u P = u := by
    apply List.filter_eq_self.mpr
    intro x k
    exact decide_eq_true ((e _ (i.subset k)).mp k)
  have t : (select u P).Sublist (select s P) := i.filter _
  rw [c] at t
  exact t.eq_of_length_le ((sub.nodup nd).length_le_of_subset b)

theorem counting {s : List X} (nd : s.Nodup) (read : List Bool → X → Prop)
    (enc : ∀ u : List X, u.Sublist s → ∃ w∈words b, ∀ x∈s, x∈u ↔ read w x) :
    s.length ≤ b := by
  have bound : (sublists s).length ≤ (words b).length := by
    apply Time.Nest.Scale.Iter.byChoice (fun u w => u=select s (read w)) (enumND nd)
    · intro u i
      obtain ⟨w,j,h'⟩ := enc u (enumOnly i)
      exact ⟨w,j,determines nd (enumOnly i) _ h'⟩
    exact fun _ _ _ a c => a.trans c.symm
  rw [enumLen] at bound
  have := wordsLen b
  exact Nat.le_of_not_gt (fun lt =>
    Nat.not_lt.mpr (Nat.pow_le_pow_right (by decide : 0<2) lt)
      (show 2^s.length < 2^(b+1) by omega))

abbrev Decoder := List Bool → Nat × Nat → Option Arcs

def Correct (G : Arcs) (d : Nat × Nat) (v : Option Arcs) : Prop :=
  match v with
  | none => ¬Connect G d.1 d.2
  | some w => Path G d.1 d.2 w

/-- One decoder, arbitrary preprocessing per graph and demand list.
On a positive instance even a walk is accepted. -/
def Bound (n p b : Nat) :=
  ∃ read : Decoder, ∀ G D : Arcs, G.Nodup → D.Nodup → Within G (List.range n) →
    Within D (List.range n) → D.length=p →
    ∃ w∈words b, ∀ d∈D, Correct G d (read w d)

def ValuePO (n p b : Nat) := Bound n p b ∧ ∀ j, Bound n p j → b≤j

theorem positive {v : Option Arcs} (ok : Correct G d v) (r : Connect G d.1 d.2) :
    ∃ u, v=some u ∧ Path G d.1 d.2 u := by
  cases v with
  | none => exact False.elim (ok r)
  | some w => exact ⟨w,rfl,ok⟩

theorem small (hn : 2≤n) (fit : p≤n*n) (v : Bound n p b) : p≤9*b := by
  let m := n/2
  obtain ⟨g,f,l⟩ := Strong.H30.many m
  let G := (Strong.H30.bipartite m).take p
  have subG : G.Sublist (Strong.H30.bipartite m) := List.take_sublist _ _
  have j := subG.nodup g.1
  have a : Within G (List.range n) := by
    intro e h
    obtain ⟨i,k⟩ := g.2 e (subG.subset h)
    simp only [List.mem_range]
    unfold m at k
    omega
  have r : G.length=min p (m*m) := by simp [G,l]
  obtain ⟨D,t,nd,inside,len⟩ := Distance.pad j a (p:=p) (by omega) fit
  obtain ⟨read,enc⟩ := v
  have le : G.length≤b := by
    apply counting j (fun w e => ∃ l, read w e=some l)
    intro U su
    obtain ⟨w,iw,c⟩ := enc U D (su.nodup j) nd (fun _ i => a _ (su.subset i)) inside len
    refine ⟨w,iw,?_⟩
    rintro ⟨x,y⟩ e
    have cor := c _ (t e)
    constructor
    · intro i
      obtain ⟨l,eq,_⟩ := positive cor (direct i)
      exact ⟨l,eq⟩
    rintro ⟨u,eq⟩
    rw [eq] at cor
    change Path U x y u at cor
    have lt : x<y := (g.2 _ (subG.subset e)).1
    cases cor with
    | nil => omega
    | step m rest =>
      cases rest with
      | nil => exact m
      | step k _ =>
        have b := subG.subset (su.subset m)
        have c := subG.subset (su.subset k)
        exact False.elim (f _ _ _ (g.2 _ b).1 (g.2 _ c).1 b c)
  have m3 : n ≤ 3*m := by unfold m;omega
  have sq := Nat.mul_le_mul m3 m3
  rw [Nat.mul_mul_mul_comm] at sq
  omega
end Oracle
end Bridge.Clean.Offline
