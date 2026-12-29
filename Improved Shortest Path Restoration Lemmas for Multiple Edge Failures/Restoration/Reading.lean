import Restoration.Scope

/-! Second reading of pp. 4, 11 and 15–17. Read a walk as an edge
word and compute its first failure by a left-to-right scan. Compare
this specification to the support-based split in the main development.
A separate check projects the actual output records of Algorithm 2. -/

namespace Restoration.Reading
open Finset

variable {V E : Type} {G : Graph V E} {x y z : V} {d a : ℝ}
  {L R : List E} {e b : E}

inductive Route (G : Graph V E) : V → V → List E → ℝ → Prop
  | stop (x : V) : Route G x x [] 0
  | move {x y z : V} {e : E} {L : List E} {d : ℝ} (h : Step G e x y)
      (r : Route G y z L d) : Route G x z (e :: L) (G.w e + d)

theorem Route.concat (p : Route G x y L a) (q : Route G y z R d) :
    Route G x z (L ++ R) (a+d) := by
  induction p with
  | stop => simpa using q
  | move s _ ih => simpa [add_assoc] using Route.move s (ih q)

variable [DecidableEq E] {F S : Finset E}

def scan (F : Finset E) : List E → Option E
  | [] => none
  | t :: ts => if t ∈ F then some t else scan F ts

theorem realize (h : Walk G x y d S) : ∃ L, Route G x y L d ∧ L.toFinset = S := by
  induction h with
  | nil => exact ⟨[],.stop _,by simp⟩
  | @cons t _ _ _ _ _ s _ ih =>
    obtain ⟨ts,p,eq⟩ := ih
    exact ⟨t::ts,.move s p,by simp [eq]⟩

theorem Route.walk (h : Route G x y L d) : Walk G x y d L.toFinset := by
  induction h with
  | stop => simpa using (Walk.nil (G := G) _)
  | move s _ ih => simpa using Walk.cons s ih

theorem scan_append (ok : Disjoint L.toFinset F) (hb : b ∈ F) :
    scan F (L ++ b :: R) = some b := by
  induction L with
  | nil => simp [scan,hb]
  | cons t L ih =>
    rw [List.toFinset_cons,disjoint_insert_left] at ok
    simp [scan,ok.1,ih ok.2]

theorem split_scan (h : Route G x y L d) (first : scan F L = some b) :
    b ∈ F ∧ ∃ u v a c P Q, Step G b u v ∧ Walk G x u a P ∧ Disjoint P F ∧
      Walk G v y c Q ∧ d = a + G.w b + c ∧ L.toFinset = P ∪ insert b Q := by
  induction h with
  | stop => simp [scan] at first
  | @move i j k t ts w s p ih =>
    rw [scan] at first
    split at first
    · next ht =>
      cases first
      exact ⟨ht,i,j,0,w,∅,_,s,.nil _,by simp,p.walk,by simp,by simp⟩
    · next ht =>
      obtain ⟨hb,u,v,r,c,P,Q,edge,left,clean,right,len,eq⟩ := ih first
      refine ⟨hb,u,v,_,c,_,Q,edge,.cons s left,disjoint_insert_left.mpr ⟨ht,clean⟩,
        right,?_,?_⟩
      · rw [len]; simp [add_assoc]
      · rw [List.toFinset_cons,eq]; simp [Finset.insert_comm]

/-- Containment of the generator is list membership, independent of order.
The first failed edge is computed from the entire list, in traversal order. -/
def ReadingLength (G : Graph V E) (F : Finset E) (x y : V) (e b : E) (d : ℝ) :=
  ∃ L, Route G x y L d ∧ scan F L = some b ∧ e ∈ L

theorem scan_iff : ReadingLength G F x y e b d ↔ Ordered.Forced G F x y e b d := by
  constructor
  · rintro ⟨L,p,h,mem⟩
    obtain ⟨hb,u,v,r,c,P,Q,s,left,ok,right,len,eq⟩ := split_scan p h
    exact ⟨hb,u,v,r,c,P,Q,s,left,ok,right,len,eq ▸ List.mem_toFinset.mpr mem⟩
  · rintro ⟨hb,u,v,r,c,P,Q,s,left,ok,right,rfl,hit⟩
    obtain ⟨A,p,rfl⟩ := realize left
    obtain ⟨B,q,rfl⟩ := realize right
    refine ⟨A ++ b::B,?_,scan_append ok hb,?_⟩
    · rw [add_assoc]
      exact p.concat (.move s q)
    · simpa [or_left_comm,or_assoc,or_comm] using hit

variable [Fintype E] [Fintype V] [DecidableEq V]

theorem scan_minimum (hb : b ∈ F) (e : E) (x y : V) :
    Ordered.Exact (Ordered.formula G F x y e b) (ReadingLength G F x y e b) :=
  (Ordered.exact_minimum hb e x y).congr fun _ => scan_iff.symm

theorem output_witness {B : Work.Matching} (C : Work.Cited E B)
    {p : Path G} {k skip i j : ℕ} {D : Finset E} (valid : p.Valid F 0 p.n)
    (simple : p.Simple) (hk : 0 < k) (hs : skip ≤ 1) (unit : skip = 0 → UnitWeights G)
    (mem : (i,j,D) ∈ (Work.execute C p F k skip).1) :
    i ≤ j ∧ j ≤ p.n ∧ D ⊆ F ∧ D.card ≤ F.card/k ∧ p.Valid D i j := by
  obtain ⟨out,_⟩ := Work.end_to_end C valid simple hk hs unit
  obtain ⟨m,cut,sets,_,_,_,_,_,rows,eq,_⟩ := out
  rw [eq] at mem
  obtain ⟨l,hl,h⟩ := List.mem_map.mp mem
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  exact rows l (Nat.le_of_lt_succ (List.mem_range.mp hl))

end Restoration.Reading
