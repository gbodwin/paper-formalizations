import FiniteBall
set_option autoImplicit false
namespace Bridge.Clean.Hop.Gap.Short
open Dye Core Time.Nest Time.Nest.Scale Time.Nest.Scale.Six
variable {P V X : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p H k b T h d : Nat}
  {q a t r : P} {x y z u v : V} {F : Levels s E A b h} {f : P → Nat} {l j : List P}
  {R : P → V → Prop}
open scoped Classical
variable {pool : List X} {L : X → V} {J : X → P}

theorem expand (ban : Ban R d) (nd : pool.Nodup)
    (inj : ∀ i∈pool, ∀ j∈pool, L i=L j → J i=J j → i=j)
    (fit : ∀ i∈pool, R (J i) (L i)) (loc : ∀ i∈pool, L i∈vs)
    (left : ∀ i∈pool, b < mass pool L (L i)) (right : ∀ i∈pool, 1 < mass pool J (J i))
    (lim : 2*h ≤ d) (i : X) (m : i∈pool) :
    b^h ≤ count vs (ball R (J i) (L i) h) := by
  induction h generalizing i with
  | zero =>
    have t : L i ∈ select vs (ball R (J i) (L i) 0) :=
      sel.mpr ⟨loc i m,[],.nil,by simp,by simp⟩
    exact List.length_pos_of_mem t
  | succ h ih =>
    let adj := select pool (fun j => L j=L i)
    let I := select adj (fun j => J j≠J i)
    have ai : adj.Nodup := sub.nodup nd
    have uniq := one ai (U:=fun j => ¬ J j≠J i)
      (fun a m b n e f => inj a (sel.mp m).1 b (sel.mp n).1 ((sel.mp m).2.trans
        (sel.mp n).2.symm) ((Classical.byContradiction e).trans (Classical.byContradiction f).symm))
    have size : b≤I.length := by
      have z := part adj (fun j => J j≠J i)
      have lt : b<adj.length := left i m
      change I.length+_=_ at z
      omega
    have useI : ∀ j∈I, j∈pool ∧ L j=L i ∧ J j≠J i := by
      intro j u
      obtain ⟨v,n⟩ := sel.mp u
      exact ⟨(sel.mp v).1,(sel.mp v).2,n⟩
    rw [Nat.pow_succ,Nat.mul_comm]
    apply Nat.le_trans (Nat.mul_le_mul_right _ size)
    apply unionBound I (sub.nodup ai) (fun j => branch R (L i) h (J j))
    · exact fun j a _ => grow ban (by omega) (fit i m) (Ne.symm (useI j a).2.2)
    · intro j a k c z u v
      obtain ⟨mj,fj,_⟩ := useI j a
      obtain ⟨mk,fk,_⟩ := useI k c
      exact inj j mj k mk (fj.trans fk.symm) (disjoint ban (by omega) u v)
    intro j a
    obtain ⟨mj,fj,_⟩ := useI j a
    have ex : ∃ u∈pool, J u=J j ∧ L u≠L i := by
      apply Classical.byContradiction
      intro no
      apply Nat.not_lt_of_ge _ (right j mj)
      have eq : ∀ u∈pool, J u=J j → L u=L i :=
        fun u z g => Classical.byContradiction (fun e => no ⟨_,z,g,e⟩)
      exact one nd (U:=fun u => J u=J j) (fun u z v w g k =>
        inj _ z _ w ((eq _ z g).trans (eq _ w k).symm) (g.trans k.symm))
    obtain ⟨u,z,g,ne⟩ := ex
    apply Nat.le_trans (ih (by omega) u z)
    apply weaker
    intro x _ reachable
    exact ⟨L u,⟨fj ▸ fit _ mj,g ▸ fit _ z⟩,Ne.symm ne,g ▸ reachable⟩

theorem moore (ban : Ban R d) (nd : pool.Nodup)
    (inj : ∀ i∈pool, ∀ j∈pool, L i=L j → J i=J j → i=j)
    (fit : ∀ i∈pool, R (J i) (L i)) (loc : ∀ i∈pool, L i∈vs)
    (labels : ∀ i∈pool, J i∈ps)
    (lim : 2*h ≤ d) (room : vs.length < b^h) :
    pool.length ≤ vs.length*b + ps.length := by
  obtain ⟨u,_,_,st,_,_,bound,v,w,lo,hi⟩ := peel L J b 1 pool vs ps loc labels
  have zero : u=[] := by
    by_cases empty : u=[]
    · exact empty
    obtain ⟨i,m⟩ := List.exists_mem_of_ne_nil u empty
    have big := expand ban (st.nodup nd) (L:=L) (J:=J)
      (fun i a j c => inj i (st.subset a) j (st.subset c))
      (fun i a => fit i (st.subset a)) (fun i a => loc i (st.subset a))
      (fun i a => lo _ (v i a)) (fun i a => hi _ (w i a)) lim i m
    exact False.elim (Nat.not_le_of_gt room (Nat.le_trans big sub.length_le))
  simpa [zero] using bound

end Bridge.Clean.Hop.Gap.Short
