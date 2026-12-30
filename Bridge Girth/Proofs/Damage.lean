import Exceptions
set_option autoImplicit false
namespace Bridge.Clean.Hop.Cone
open Dye
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p k T m L H i j c : Nat} {r q a : P} {x y z : V}
variable {U : P × V → Int} {B : P × V → Nat} {G : Graph V} {l d : Nat}

variable {R S : List (V × V)}
theorem partialEdge (D : Data E s ps vs) (w : Off E ps U R)
    (mr : r ∈ ps) (e : partialNet E U R x y c) : Controlled E s S r U x y c 1 := by
  obtain ⟨⟨q,h,eq⟩,ok⟩ := e
  by_cases same : r=q
  · subst q
    exact ⟨Int.le_of_eq eq.symm,fun _ => .inr ⟨h.1,rfl,rfl,.inl (Nat.le_of_eq (unit D h))⟩⟩
  have := (w h ok).2 r mr same
  exact ⟨by omega,by omega⟩

theorem partialJump (D : Data E s ps vs) (w : Off E ps U R)
    (mr : r ∈ ps) (e : boost (partialNet E U R) S x y c) :
    Controlled E s (R++S) r U x y c 1 := by
  rcases e with h|⟨m,_,g⟩
  · exact partialEdge D w mr h
  obtain ⟨le,b⟩ := accumulate (S := S) D (fun _ _ _ => partialEdge D w mr) g
  refine ⟨le,fun eq => ?_⟩
  rcases b eq with a|⟨h,_⟩
  · exact .inl a
  exact .inr ⟨h,rfl,rfl,.inr ⟨x,⟨y,List.mem_append.mpr (.inr m),h⟩,Nat.le_refl _,D.rise h⟩⟩

theorem damaged (D : Data E s ps vs) (o : UniqueOwner E)
    (h : ¬ Balance form (remaining E ps vs R)) (eh : EH vs.length p H) :
    s.length ≤ (H+1)*(R.length+p+ps.length) := by
  obtain ⟨U,w⟩ := avoiding D h
  obtain ⟨S,b,g⟩ := eh _ _ _ D.vertices rfl (partialValid D o w)
  have C : Cover E s (R++S) H := by
    intro r x y e
    rcases partialTrip D w e (k := ix E s r y) (by omega)
        (S := R++S) (fun _ m => List.mem_append.mpr (.inl m)) with skip|⟨_,_,t,price⟩
    · exact .inr skip
    obtain ⟨d,j,dc,jh,u⟩ := g t
    have mr : r ∈ ps := D.row _ (D.sys.support e).1
    obtain ⟨le,h⟩ := accumulate D (fun _ _ _ => partialJump D w mr) u
    rcases h (by omega) with ⟨eq,_⟩|⟨_,_,_,a⟩
    · subst y; exact False.elim (D.sys.irr e)
    exact a.imp_left (by omega)
  have pay : (marks E s (R++S)).length ≤ (R++S).length := by
    apply Time.Nest.Scale.Iter.byChoice
      (fun z t => z.2 = t.1 ∧ E z.1 z.2 t.2) (sub.nodup D.nd)
    · intro z hz
      obtain ⟨y,hy,ed⟩ := (sel.mp hz).2
      exact ⟨_,hy,rfl,ed⟩
    rintro ⟨a,x⟩ ⟨u,y⟩ ⟨v,z⟩ ⟨ex,e⟩ ⟨ey,f⟩
    change x=v at ex; change y=v at ey; subst x; subst y
    exact Prod.ext (o e f) rfl
  have a := mon (s := ps) (fun r _ => localCount D C r)
  rw [Time.Nest.totalMass D.labels D.row,scale,add,Dye.const,Nat.mul_one,
    Time.Nest.totalMass (l := marks E s (R++S)) D.labels
      (fun z m => D.row z (sel.mp m).1)] at a
  rw [List.length_append] at pay
  exact Nat.le_trans a (Nat.mul_le_mul_left _ (by omega))

theorem repaired (D : Data E s ps vs) (ord : Strict A) (free : Free E A k) (hk : 2≤k)
    (h : ¬ Balance form (remaining E ps vs R)) (eh : EH vs.length p H)
    (hn : 2 ≤ vs.length) (budget : R.length ≤ m*p) (lab : ps.length=p) :
    s.length ≤ 2*(m+2)*H*p := by
  have a := damaged D (fun _ _ _ _ => (Time.law D ord free hk).own) h eh
  have b : R.length+p+ps.length ≤ (m+2)*p := by rw [Nat.add_mul,Nat.two_mul]; omega
  have c : H+1 ≤ 2*H := by have := nonzero eh hn; omega
  exact Nat.le_trans a (Nat.le_trans (Nat.mul_le_mul c b) (Nat.le_of_eq (by ac_rfl)))

end Bridge.Clean.Hop.Cone
