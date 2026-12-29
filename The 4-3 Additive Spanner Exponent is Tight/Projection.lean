import Additive.Deletion

/-! Claim 4 for all walks. Record ports and merge successive visits to the
same clique, including excursions returning to that clique. -/
namespace Projection
open AdditiveLB AdditiveLB.Base SimpleGraph Classical
noncomputable section
variable {V P : Type} {k : ℕ} (B : Base V P k)
abbrev N (V P : Type) (k : ℕ) := Node V P k

def dock (x : N V P k) : Option (Outer V) :=
  if x.2.val = 0 then some (origin B x.1)
  else if x.2.val = radius k then some (dest B x.1) else none

def record : List (N V P k) → List (Outer V)
  | [] => []
  | x :: xs =>
    let rest := record xs
    match dock B x with
    | none => rest
    | some z => if rest.head? = some z then rest else z :: rest

def debt (x : N V P k) (z : Outer V) (n m : ℕ) :=
  (z = origin B x.1 ∧ n*radius k + x.2.val ≤ m) ∨
  (z = dest B x.1 ∧ n*radius k + (radius k-x.2.val) ≤ m)

def state (x : N V P k) (z : Outer V) (n m : ℕ) :=
  debt B x z n m ∧ ∀ u, dock B x = some u → u = z

theorem left_dock (a : Arc V P k) : dock B (left a) = some (origin B a) := by simp [dock,left]
theorem right_dock (a : Arc V P k) : dock B (right a) = some (dest B a) := by
  simp [dock,right,radius]

theorem support_head {z t : Outer V} (q : (packed B).Walk z t) : q.support.head? = some z := by
  cases q <;> simp

theorem waiting {x z n m} (h : debt B x z n m) : n*radius k ≤ m := by
  rcases h with ⟨_,h⟩|⟨_,h⟩ <;> omega

theorem same {x : N V P k} {z : Outer V} {n m : ℕ}
    (h : dock B x = some z) (l : n*radius k ≤ m) : debt B x z n (m+1) := by
  unfold dock at h
  split at h
  · exact Or.inl ⟨(Option.some.inj h).symm,by omega⟩
  split at h
  · exact Or.inr ⟨(Option.some.inj h).symm,by omega⟩
  contradiction

theorem hop {x y : N V P k} {z : Outer V} {n m : ℕ}
    (e : (graph B Set.univ).Adj x y) (t : state B y z n m) : debt B x z n (m+1) := by
  have along (h : x.1 = y.1) (i : x.2.val ≤ y.2.val+1) (j : y.2.val ≤ x.2.val+1) :
      debt B x z n (m+1) := by
    unfold debt
    rw [h]
    rcases t.1 with ⟨u,w⟩|⟨u,w⟩
    · exact .inl ⟨u,by omega⟩
    · exact .inr ⟨u,by omega⟩
  have within (e' : dock B x = dock B y) (d : ∃ v, dock B y = some v) : debt B x z n (m+1) := by
    obtain ⟨v,hv⟩ := d
    obtain rfl := t.2 v hv
    exact same B (e'.trans hv) (waiting B t.1)
  rcases e.2 with e|e
  · cases e with
    | step _ _ u h => exact along u (by omega) (by omega)
    | start _ _ u => exact within (by rw [left_dock,left_dock,u]) ⟨_,left_dock B _⟩
    | finish _ _ u => exact within (by rw [right_dock,right_dock,u]) ⟨_,right_dock B _⟩
    | turn _ _ u _ => exact within (by rw [right_dock,left_dock,u]) ⟨_,left_dock B _⟩
  · cases e with
    | step _ _ u h => exact along u.symm (by omega) (by omega)
    | start _ _ u => exact within (by rw [left_dock,left_dock,u]) ⟨_,left_dock B _⟩
    | finish _ _ u => exact within (by rw [right_dock,right_dock,u]) ⟨_,right_dock B _⟩
    | turn _ _ u _ => exact within (by rw [left_dock,right_dock,u]) ⟨_,right_dock B _⟩

theorem change_clique {x : N V P k} {z u : Outer V} {n m : ℕ}
    (e : dock B x = some u) (ne : z ≠ u) (h : debt B x z n m) :
    (packed B).Adj u z ∧ debt B x u (n+1) m := by
  unfold dock at e
  split at e
  · have a := (Option.some.inj e).symm
    rcases h with ⟨p,_⟩|⟨p,l⟩
    · exact absurd (p.trans a.symm) ne
    · exact ⟨⟨x.1,.inl ⟨a,p⟩⟩,.inl ⟨a,by rw [Nat.succ_mul]; omega⟩⟩
  split at e
  · have a := (Option.some.inj e).symm
    rcases h with ⟨p,l⟩|⟨p,_⟩
    · exact ⟨⟨x.1,.inr ⟨p,a⟩⟩,.inr ⟨a,by rw [Nat.succ_mul]; omega⟩⟩
    · exact absurd (p.trans a.symm) ne
  contradiction

theorem project {x y : N V P k} {t : Outer V}
    (w : (graph B Set.univ).Walk x y) (last : dock B y = some t) :
    ∃ z, ∃ q : (packed B).Walk z t, record B w.support = q.support ∧
      state B x z q.length w.length := by
  induction w with
  | @nil x =>
    refine ⟨t,.nil,by simp [record,last],?_,fun u eu ↦ Option.some.inj (eu.symm.trans last)⟩
    unfold dock at last
    split at last
    · exact .inl ⟨(Option.some.inj last).symm,by simp_all⟩
    split at last
    · exact .inr ⟨(Option.some.inj last).symm,by simp_all⟩
    contradiction
  | @cons x y v e w ih =>
    obtain ⟨z,q,eq,h⟩ := ih last
    have d := hop B e h
    rw [Walk.support_cons,record,eq,Walk.length_cons]
    cases ex : dock B x with
    | none => exact ⟨z,q,rfl,d,by simp [ex]⟩
    | some u =>
      by_cases ne : z = u
      · subst u
        exact ⟨z,q,by simp [support_head],d,fun s hs ↦ Option.some.inj (hs.symm.trans ex)⟩
      obtain ⟨adj,fee⟩ := change_clique B ex ne d
      exact ⟨u,.cons adj q,by simp [support_head,ne],fee,
        fun s hs ↦ Option.some.inj (hs.symm.trans ex)⟩

theorem claim_four (r : P × P) (hk : 0 < k)
    (w : (graph B Set.univ).Walk (src B r hk) (tgt B r hk))
    (short : w.length < cost k+2*k) :
    record B w.support = (List.range (2*k+1)).map (rho B r) := by
  have st : dock B (src B r hk) = some (rho B r 0) := left_dock B _
  have en : dock B (tgt B r hk) = some (rho B r (2*k)) := by
    rw [tgt,right_dock]
    simp [Y,dest,rho,show k-1+1=k by omega,show (2*k+1)/2=k by omega]
  obtain ⟨z,q,eq,h⟩ := project B w en
  have ez := h.2 _ st
  subst z
  have bound := waiting B h.1
  have len : q.length ≤ 2*k := by
    by_contra! long
    have m := Nat.mul_le_mul_right (radius k) long
    rw [Nat.succ_mul] at m
    unfold cost at short
    rw [Nat.mul_add,Nat.mul_one] at short
    unfold radius at *
    omega
  obtain ⟨e,all⟩ := (packed_route B r hk).unique q len
  rw [eq]
  apply List.ext_getElem (by simp [e])
  intro i hi _
  rw [Walk.support_getElem_eq_getVert,List.getElem_map,List.getElem_range]
  rw [Walk.length_support,e] at hi
  exact all _ (by omega)

#print axioms claim_four
end
end Projection
