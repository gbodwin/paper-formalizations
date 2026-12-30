import SupportPrice
set_option autoImplicit false
namespace Bridge.Clean.Hop.Cone
open Dye
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p k T m L H i j c : Nat} {r q a : P} {x y z : V}
variable {U : P × V → Int} {B : P × V → Nat} {G : Graph V} {l d : Nat}

theorem coverNet (D : Data E s ps vs) (w : Wins E ps U)
    (eh : EH vs.length p H) : ∃ S : List (V × V), S.length ≤ p ∧ Cover E s S H := by
  obtain ⟨S,b,g⟩ := eh _ _ _ D.vertices rfl (valid D w)
  refine ⟨S,b,?_⟩
  intro r x y e
  obtain ⟨c,m,t,price⟩ := (interval D w e (k := ix E s r y) (by omega)).1
  obtain ⟨d,j,dc,jh,u⟩ := g t
  have mr : r ∈ ps := D.row _ (D.sys.support e).1
  obtain ⟨le,h⟩ := accumulate D (fun _ _ _ => jumpControl D w mr) u
  rcases h (by omega) with ⟨eq,_⟩|⟨_,_,_,a⟩
  · subst y; exact False.elim (D.sys.irr e)
  exact a.imp_left (by omega)

theorem pay (D : Data E s ps vs) (w : Wins E ps U) {S : List (V × V)} :
    (marks E s S).length ≤ S.length := by
  apply Time.Nest.Scale.Iter.byChoice
    (fun z t => z.2 = t.1 ∧ E z.1 z.2 t.2) (sub.nodup D.nd)
  · intro z hz
    obtain ⟨y,hy,ed⟩ := (sel.mp hz).2
    exact ⟨_,hy,rfl,ed⟩
  rintro ⟨a,x⟩ ⟨b,y⟩ ⟨u,v⟩ ⟨ex,e⟩ ⟨ey,f⟩
  change x=u at ex; change y=u at ey; subst x; subst y
  exact Prod.ext (sole D w e f) rfl

theorem accounting (D : Data E s ps vs) (w : Wins E ps U)
    (eh : EH vs.length p H) :
    ∃ M : P → Nat, total ps M ≤ p ∧
      ∀ r, mass s Prod.fst r ≤ (H+1)*(M r+1) := by
  obtain ⟨S,b,C⟩ := coverNet D w eh
  refine ⟨mass (marks E s S) Prod.fst,?_,localCount D C⟩
  rw [Time.Nest.totalMass (l := marks E s S) D.labels (fun z m => D.row z (sel.mp m).1)]
  exact Nat.le_trans (pay D w) b

theorem linearHop (D : Data E s ps vs) (h : ¬ Blocked E ps vs)
    (eh : EH vs.length p H) : s.length ≤ (H+1)*(p+ps.length) := by
  obtain ⟨U,w⟩ := (alternative D).mpr h
  obtain ⟨M,b,cover⟩ := accounting D w eh
  have a := mon (s := ps) (fun r _ => cover r)
  rw [Time.Nest.totalMass D.labels D.row,scale,add,Dye.const,Nat.mul_one] at a
  exact Nat.le_trans a (Nat.mul_le_mul_left _ (Nat.add_le_add_right b _))

theorem longRows (D : Data E s ps vs) (h : ¬ Blocked E ps vs)
    (eh : EH vs.length p H) (big : ∀ r ∈ ps, H+1 < mass s Prod.fst r) :
    ps.length ≤ p := by
  obtain ⟨U,w⟩ := (alternative D).mpr h
  obtain ⟨M,b,cover⟩ := accounting D w eh
  have a := mon (s := ps) (f := fun _ => 1) (g := M) (by
    intro r m
    by_cases z : M r = 0
    · have c := cover r
      rw [z,Nat.zero_add,Nat.mul_one] at c
      exact False.elim (Nat.not_lt.mpr c (big r m))
    omega)
  rw [Dye.const,Nat.mul_one] at a
  exact Nat.le_trans a b

/-- A replacement witness need only have comparable incidence and label budgets. -/
theorem replacement (D : Data E s ps vs) (h : ¬ Blocked E ps vs)
    (eh : EH vs.length p H) (hn : 2 ≤ vs.length)
    {C K : Nat} (share : T ≤ C * s.length) (budget : ps.length ≤ K*p) :
    T ≤ (2*C*(K+1))*H*p := by
  have a : H+1 ≤ 2*H := by have := nonzero eh hn; omega
  have b : p+ps.length ≤ (K+1)*p := by rw [Nat.succ_mul]; omega
  apply Nat.le_trans share
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans (linearHop D h eh) (Nat.mul_le_mul a b)))
  exact Nat.le_of_eq (by ac_rfl)

end Bridge.Clean.Hop.Cone
