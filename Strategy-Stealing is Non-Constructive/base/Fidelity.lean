import Readback
namespace Steal.Code.Readback

variable (q : General.Query)
theorem toEval (A R : Hand Name) (e : Expr q.I q.J) :
    (toForm q.u q.v e).eval A R ↔
      e.eval (fun i => A (q.u i)) (fun j => R (q.v j)) := by
  induction e <;> simp_all [toForm,Expr.eval]

theorem toRun (A R : Hand Name) (L : Layer q.I q.J) :
    (fun j => runLayer A R (toLayer q.u q.v L) (q.v j)) =
      runLayer (fun i => A (q.u i)) (fun j => R (q.v j)) L := by
  funext j
  apply propext
  constructor
  · rintro ⟨s,m,h⟩
    obtain ⟨⟨k,t⟩,u,e⟩ := List.mem_map.mp m
    have eq := q.iv k j (congrArg Prod.fst e)
    subst k
    cases e
    exact ⟨_,u,(toEval q A R t).mp h⟩
  · rintro ⟨s,m,h⟩
    exact ⟨_,List.mem_map.mpr ⟨(j,s),m,rfl⟩,(toEval q A R s).mpr h⟩

theorem toAccept (A : Hand Name) (C : Circuit q.I q.J) :
    (toNet q.u q.v C).accept A ↔ C.accept (fun i => A (q.u i)) := by
  have fold (Ls : List (Layer q.I q.J)) (R : Hand Name) :
      (fun j => (Ls.map (toLayer q.u q.v)).foldl (runLayer A) R (q.v j)) =
        Ls.foldl (runLayer (fun i => A (q.u i))) (fun j => R (q.v j)) := by
    induction Ls generalizing R with
    | nil => rfl
    | cons L Ls ih => simp only [List.map_cons,List.foldl_cons,ih,toRun]
  unfold Circuit.accept toNet
  rw [toEval,fold]
  rfl

theorem toWins (A : Hand Name) (C : Circuit q.I q.J) :
    (toNet q.u q.v C).wins A ↔ C.wins (fun i => A (q.u i)) := by
  constructor
  · rintro ⟨S,s,h⟩
    exact ⟨_,fun i => s (q.u i),(toAccept q S C).mp h⟩
  · rintro ⟨S,s,h⟩
    let T : Hand Name := fun x => ∃ i, q.u i = x ∧ S i
    have eq : (fun i => T (q.u i)) = S := by
      funext i
      apply propext
      exact ⟨fun ⟨j,e,a⟩ => (q.iu j i e) ▸ a,fun a => ⟨i,rfl,a⟩⟩
    refine ⟨T,?_,(toAccept q T C).mpr (eq.symm ▸ h)⟩
    rintro _ ⟨i,rfl,a⟩
    exact s i a

variable {q r : General.Query}
def Match (q r : General.Query) (A : Hand q.I) (B : Hand r.I) :=
  ∀ i j, q.u i = r.u j → (A i ↔ B j)
theorem extend {A : Hand q.I} {B : Hand r.I} (h : Match q r A B)
    {i : q.I} {j : r.I} (e : q.u i = r.u j) :
    Match q r (put A i) (put B j) := by
  intro x y f
  have eq : x = i ↔ y = j :=
    ⟨fun a => r.iu y j (by rw [← f,a,e]),fun b => q.iu x i (by rw [f,b,e])⟩
  exact or_congr eq (h x y f)

theorem sameWins {C : Circuit q.I q.J} {D : Circuit r.I r.J}
    (wire : q.xs.map q.u = r.xs.map r.u)
    (netEq : toNet q.u q.v C = toNet r.u r.v D)
    {A : Hand q.I} {B : Hand r.I} (h : Match q r A B) : C.wins A ↔ D.wins B := by
  let S : Hand Name := fun x => ∃ i, q.u i = x ∧ A i
  have l : (fun i => S (q.u i)) = A := by
    funext i
    apply propext
    exact ⟨fun ⟨j,e,a⟩ => (q.iu j i e) ▸ a,fun a => ⟨i,rfl,a⟩⟩
  have m : (fun i => S (r.u i)) = B := by
    funext j
    have t : r.u j ∈ q.xs.map q.u := wire.symm ▸ List.mem_map.mpr ⟨j,r.cover _,rfl⟩
    obtain ⟨i,_,e⟩ := List.mem_map.mp t
    apply propext
    exact ⟨fun ⟨k,g,a⟩ => (h k j g).mp a,fun b => ⟨i,e,(h i j e).mpr b⟩⟩
  have a := toWins q S C
  rwa [netEq,toWins,m,l,iff_comm] at a

theorem moveFor (wire : q.xs.map q.u = r.xs.map r.u) (i : q.I) :
    ∃ j, q.u i = r.u j := by
  have t : q.u i ∈ r.xs.map r.u := wire ▸ List.mem_map.mpr ⟨i,q.cover _,rfl⟩
  obtain ⟨j,_,e⟩ := List.mem_map.mp t
  exact ⟨j,e.symm⟩

theorem simulate {C D : Circuit q.I q.J} {U V : Circuit r.I r.J}
    (wire : q.xs.map q.u = r.xs.map r.u)
    (c : toNet q.u q.v C = toNet r.u r.v U)
    (d : toNet q.u q.v D = toNet r.u r.v V)
    {A B : Hand q.I} {t : Bool} (g : Force C.wins D.wins t A B)
    {X Y : Hand r.I} (a : Match q r A X) (b : Match q r B Y) :
    Force U.wins V.wins t X Y := by
  induction g generalizing X Y with
  | done h n => exact .done ((sameWins wire c a).mp h) (fun v => n ((sameWins wire d b).mpr v))
  | @play _ _ i n f _ ih =>
    obtain ⟨j,e⟩ := moveFor wire i
    exact .play (fun v => n ((sameWins wire d b).mpr v))
      ⟨fun x => f.1 ((a _ _ e).mpr x),fun y => f.2 ((b _ _ e).mpr y)⟩ (ih (extend a e) b)
  | wait n live _ ih =>
    obtain ⟨i,f⟩ := live
    obtain ⟨j,e⟩ := moveFor wire i
    refine .wait (fun v => n ((sameWins wire d b).mpr v))
      ⟨j,fun y => f.1 ((b _ _ e).mpr y),fun x => f.2 ((a _ _ e).mpr x)⟩ ?_
    intro k hk
    obtain ⟨s,w⟩ := moveFor wire.symm k
    exact ih s ⟨fun z => hk.1 ((b _ _ w.symm).mp z),fun z => hk.2 ((a _ _ w.symm).mp z)⟩
      a (extend b w.symm)

open Compute
theorem movesEq (h : raw q = raw r) (i : q.I) (j : r.I) (e : q.u i = r.u j) :
    (first q.C q.D i ↔ first r.C r.D j) ∧ (safe q.C q.D i ↔ safe r.C r.D j) := by
  obtain ⟨w,h⟩ := Prod.mk.inj h
  obtain ⟨c,d⟩ := Prod.mk.inj h
  have l : Match q r nil nil := fun _ _ _ => Iff.rfl
  have m : Match r q nil nil := fun _ _ _ => Iff.rfl
  exact ⟨⟨fun f => simulate w c d f (extend l e) l,
           fun f => simulate w.symm c.symm d.symm f (extend m e.symm) m⟩,
         ⟨fun n f => n (simulate w.symm d.symm c.symm f m (extend m e.symm)),
           fun n f => n (simulate w d c f l (extend l e))⟩⟩

theorem answerTransfer (h : raw q = raw r) (y : Name) :
    General.problem.answers q y → General.problem.answers r y := by
  rintro ⟨i,rfl,u,v⟩
  have w : q.xs.map q.u = r.xs.map r.u := (Prod.mk.inj h).1
  obtain ⟨j,e⟩ := moveFor w i
  refine ⟨j,e.symm,?_,?_⟩
  · intro b f
    obtain ⟨a,k⟩ := moveFor w.symm b
    exact (movesEq h i j e).1.mp (u a ((movesEq h.symm b a k).1.mp f))
  · intro b f
    obtain ⟨a,k⟩ := moveFor w.symm b
    exact (movesEq h i j e).2.mp (v a ((movesEq h.symm b a k).2.mp f))

open Tapes
def Faithful (P : Search) := ∀ q r : P.Query, stream (P.render q) = stream (P.render r) →
    ∀ y, P.answers q y ↔ P.answers r y

theorem generalFaithful : Faithful General.problem := by
  intro q r e y
  have a := congrArg decode (stream_injective _ _ e)
  change decode (General.problem.render q) = decode (General.problem.render r) at a
  have a := (roundTrip q).symm.trans (a.trans (roundTrip r))
  have h := Option.some.inj a
  exact ⟨answerTransfer h y,answerTransfer h.symm y⟩
theorem smmFaithful : Faithful SMMMove :=
  fun q r => generalFaithful (General.includeQuery q) (General.includeQuery r)

open Order
theorem rows {X : Type} (xs ys : List X) (P Q : Order X)
    (eq : (ys.flatMap fun x => xs.map fun y => bit (P.le x y)) =
      (ys.flatMap fun x => xs.map fun y => bit (Q.le x y))) :
    ∀ i ∈ ys, ∀ j ∈ xs, P.le i j = Q.le i j := by
  induction ys with
  | nil => simp
  | cons a ys ih =>
    simp only [List.flatMap_cons] at eq
    have len : (xs.map fun y => bit (P.le a y)).length =
        (xs.map fun y => bit (Q.le a y)).length := by simp
    obtain ⟨u,v⟩ := List.append_inj eq len
    intro i m j h
    rcases List.mem_cons.mp m with rfl|t
    · exact bitInj (List.map_inj_left.mp u j h)
    · exact ih v _ t _ h

theorem mpFaithful : Faithful MPMove := by
  rintro ⟨n,P,p⟩ ⟨m,Q,r⟩ e y
  have a := stream_injective _ _ e
  change (n+1) :: matrix (elements n) P = (m+1) :: matrix (elements m) Q at a
  obtain ⟨eq,k⟩ := List.cons.inj a
  have same : n = m := by omega
  subst m
  have c : Covers (elements n) := by rintro (_|i) <;> simp [elements]
  have le : P.le = Q.le := by
    funext i j
    exact rows _ _ P Q k i (c i) j (c j)
  cases P
  cases Q
  cases le
  exact Iff.rfl
end Steal.Code.Readback
