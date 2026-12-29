import VeryFaulty.Matching
namespace VeryFaulty.Unit.AB
open Tracks Corridor Sum Finset
variable {S P A C : Type} {h : ℕ}

/-- Two parity layers of the alternating product. The middle of each
layer pair is odd. Every incidence has its own clique port. -/
abbrev Joint (P C : Type) (h : ℕ) :=
  (C × Fin (h+1) × P × P) ⊕ (C × Fin h × P × P)
abbrev Port (P A C : Type) (h : ℕ) := Joint P C h × Bool × Option (C × A)
abbrev N (S P A C : Type) (h : ℕ) := Node (Port P A C h) (Lane S P A C h) (6*h)
abbrev evenJ (c : C) (i : Fin (h+1)) (p q : P) : Joint P C h := inl (c,i,p,q)
abbrev oddJ (c : C) (i : Fin h) (p q : P) : Joint P C h := inr (c,i,p,q)
variable (T : System S P A h) (o : C)
def outP : Lane S P A C h → Port P A C h
  | (false,c,i,s,q,a) => (evenJ (copyAt o c i.castSucc) i.castSucc (T.pos s a i.castSucc) q,true,some (c,a))
  | (true,c,i,t,p,b) => (oddJ c i p (T.pos t b i.castSucc),true,some (c,b))
def inP : Lane S P A C h → Port P A C h
  | (false,c,i,s,q,a) => (oddJ c i (T.pos s a i.succ) q,false,some (c,a))
  | (true,c,i,t,p,b) => (evenJ c i.succ p (T.pos t b i.succ),false,some (c,b))

abbrev left (x : S × S) : N S P A C h :=
  inl (evenJ o 0 (T.start x.1) (T.start x.2),false,none)
abbrev right (v : C × P × P) : N S P A C h :=
  inl (evenJ v.1 (Fin.last h) v.2.1 v.2.2,true,none)

/-- An ordered incoming-to-outgoing clique turn belongs to r exactly
when its two coordinates, directions and copy are the prescribed ones. -/
def Own (r : RouteId S A C) (x y : Port P A C h) :=
  let c := r.1
  let s := r.2.1
  let t := r.2.2.1
  let a := r.2.2.2.1
  let b := r.2.2.2.2
  x.1 = y.1 ∧ x.2.1 = false ∧ y.2.1 = true ∧
  match x.1 with
  | inl (k,i,p,q) => k = c ∧ 0 < i.val ∧ i.val < h ∧ p = T.pos s a i ∧ q = T.pos t b i ∧
      x.2.2 = some (c,b) ∧ y.2.2 = some (c,a)
  | inr (k,i,p,q) => k = c ∧ p = T.pos s a i.succ ∧ q = T.pos t b i.castSucc ∧
      x.2.2 = some (c,a) ∧ y.2.2 = some (c,b)

theorem unique {r w : RouteId S A C} {x y : Port P A C h}
    (a : Own T r x y) (b : Own T w x y) : r = w := by
  rcases r with ⟨c,s,t,u,v⟩
  rcases w with ⟨k,l,m,j,n⟩
  rcases x with ⟨⟨b,i,p,q⟩|⟨b,i,p,q⟩,f,d⟩ <;> simp only [Own] at a b
  · obtain ⟨_,_,_,rfl,_,_,hp,hq,hu,hv⟩ := a
    obtain ⟨_,_,_,rfl,_,_,hp',hq',hu',hv'⟩ := b
    obtain rfl := (Prod.mk.inj (Option.some.inj (hu.symm.trans hu'))).2
    obtain rfl := (Prod.mk.inj (Option.some.inj (hv.symm.trans hv'))).2
    rw [T.inj _ _ (hp.symm.trans hp'),T.inj _ _ (hq.symm.trans hq')]
  · obtain ⟨_,_,_,rfl,hp,hq,hu,hv⟩ := a
    obtain ⟨_,_,_,rfl,hp',hq',hu',hv'⟩ := b
    obtain rfl := (Prod.mk.inj (Option.some.inj (hu.symm.trans hu'))).2
    obtain rfl := (Prod.mk.inj (Option.some.inj (hv.symm.trans hv'))).2
    rw [T.inj _ _ (hp.symm.trans hp'),T.inj _ _ (hq.symm.trans hq')]

variable [Fintype S] [Fintype A] [Fintype P] [Fintype C]
noncomputable def before (x y : Port P A C h) :=
  (x.2.1 = false ∧ y.2.1 = true) ∨
  (x.2.1 = y.2.1 ∧ Fintype.equivFin _ x < Fintype.equivFin _ y)

noncomputable def network (z : RouteId S A C → Bool) :
    Links (Port P A C h) (Lane S P A C h) :=
  ⟨outP T o,inP T,fun _ => True,
    fun x y => x.1 = y.1 ∧ before x y ∧ ∀ r, Own T r x y → z r = true⟩
noncomputable def core (z : RouteId S A C → Bool) := graph (network T o z) (6*h)
def dist (h : ℕ) := h*(2*(6*h+2))+1

theorem simple (z : RouteId S A C → Bool) : Clean (core T o z) := by
  apply Corridor.clean
  · rintro x y ⟨_,a,_⟩ ⟨_,b,_⟩
    unfold before at a b
    rcases a with ⟨_,_⟩|⟨_,p⟩ <;> rcases b with ⟨_,_⟩|⟨_,q⟩ <;> first | exact (lt_asymm p q) | grind
  · rintro ⟨_|_,c,i,s,p,a⟩ _ <;> simp [network,outP,inP,evenJ,oddJ]

theorem survives (hh : 0 < h) (z : RouteId S A C → Bool) (c : C) (s t : S) (a b : A)
    (hz : z (c,s,t,a,b) = true) :
    Walk (core T o z) one (left T o (s,t)) (right (y T (c,s,t,a,b))) (dist h) := by
  let K := network T o z
  let fromPort := fun i : Fin (h+1) =>
    (evenJ (copyAt o c i) i (T.pos s a i) (T.pos t b i), false,
      if i.val = 0 then none else some (c,b))
  have reach (i : Fin (h+1)) :
      Walk (core T o z) one (left T o (s,t)) (inl (fromPort i)) (i.val*(2*(6*h+2))) := by
    induction i using Fin.induction with
    | zero => simp only [fromPort,copyAt,Fin.val_zero,ite_true,T.initial,zero_mul]; exact .nil
    | succ i ih =>
      let l : Lane S P A C h := (false,c,i,s,T.pos t b i.castSucc,a)
      let r : Lane S P A C h := (true,c,i,t,T.pos s a i.succ,b)
      have first : (inl (fromPort i.castSucc),inl (K.src l)) ∈ graph K (6*h) := by
        refine (mem K).mpr ⟨rfl,.inl ⟨rfl,rfl⟩,?_⟩
        intro w hw
        by_cases eq : i.val = 0
        · simp [Own,fromPort,evenJ,eq] at hw
        apply (unique T hw (r := w) (w := (c,s,t,a,b)) ?_).symm ▸ hz
        simp [Own,fromPort,evenJ,copyAt,eq,K,network,outP,l,i.isLt,Nat.pos_of_ne_zero eq]
      have gate : (inl (K.dst l),inl (K.src r)) ∈ graph K (6*h) := by
        refine (mem K).mpr ⟨rfl,.inl ⟨rfl,rfl⟩,?_⟩
        intro w hw
        have eq := unique T hw (w := (c,s,t,a,b)) (by simp [Own,K,network,outP,inP,l,r,oddJ])
        rwa [eq]
      have p := (((ih.forward first).append (along K (by omega) l trivial)).forward gate).append
        (along K (by omega) r trivial)
      rw [show fromPort i.succ = K.dst r by simp [fromPort,K,network,inP,r,copyAt],
        Fin.val_succ,show (i.val+1)*(2*(6*h+2)) =
        i.val*(2*(6*h+2))+1+(6*h+1)+1+(6*h+1) by ring]
      exact p
  have last : (inl (fromPort (Fin.last h)),right (y T (c,s,t,a,b))) ∈ graph K (6*h) := by
    refine (mem K).mpr ⟨by simp [fromPort,copyAt,y,hh.ne'],.inl ⟨rfl,rfl⟩,?_⟩
    intro w hw; simp [Own,fromPort,evenJ] at hw
  exact (reach (Fin.last h)).forward last
end VeryFaulty.Unit.AB
