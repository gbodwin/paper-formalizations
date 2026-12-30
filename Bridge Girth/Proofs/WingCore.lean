import WingPeel
set_option autoImplicit false
namespace Bridge.Clean.Wing
variable {X Y Z : Type} {s : List X} {l : List Y} {r : List Z} {d : Nat}
  {f : X → Y} {g : X → Z}

theorem core (ok : List X → Prop) (zero : ok []) (nd : s.Nodup) (pd : 0<d)
    (left : ∀ x∈s, f x∈l) (right : ∀ x∈s, g x∈r) :
    ∃ c t, List.Sublist c s ∧ List.Sublist t s ∧
      s.length≤c.length+16*d*d*t.length ∧ ok t ∧
      (∀ x∈c, Rich (critical ok) f g l r d c x) := by
  obtain ⟨c,u,cs,us,cost,gc,a,b,fit,good⟩ := peeled ok zero nd f g l r d
  obtain ⟨v,vu,i,j⟩ := oneKey f a (by omega : 0<2*d)
    (fun x m => ⟨left x (us.subset m),(fit x m).1,(fit x m).2.2.1,
      Nat.mul_le_mul_left 2 (fit x m).2.2.2.2.1⟩)
  obtain ⟨t,tv,k,e⟩ := oneKey g b (by omega : 0<2*d)
    (fun x m => ⟨right x (us.subset (vu.subset m)),(fit x (vu.subset m)).2.1,
      (fit x (vu.subset m)).2.2.2.1,Nat.mul_le_mul_left 2 (fit x (vu.subset m)).2.2.2.2.2⟩)
  have tu := tv.trans vu
  refine ⟨c,t,cs,tu.trans us,Nat.le_trans cost (Nat.add_le_add_left ?_ _),
    good t tu (fun x m z h => ⟨j x (tv.subset m) z (tv.subset h),e x m z h⟩),gc⟩
  apply Nat.le_trans i
  apply Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (2*d) k))
  exact Nat.le_of_eq (by rw [show 16=2*2*2*2 by decide];ac_rfl)

variable {P V : Type} {u : Rows P V} {ps : List P} {vs : List V}
  {E : Edge P V} {A : P → P → Prop} {n p T k H : Nat} {o : Bool}

def legal (E : Edge P V) (A : P → P → Prop) (k : Nat) (t : Rows P V) :=
  Free (restrict E (inc t)) A k

theorem empty (E : Edge P V) (A : P → P → Prop) (k : Nat) : legal E A k [] := by
  intro _ _ _ _ _ w
  exact List.not_mem_nil w.river.2.1

def role (E : Edge P V) (A : P → P → Prop) (k : Nat)
    (hit : P × V → Rows P V → Prop) :=
  ∀ t, (∀ x∈t, ¬ hit x t) → legal E A k t

def endAt (E : Edge P V) (A : P → P → Prop) (k : Nat)
    (last : Bool) (x : P × V) (t : Rows P V) :=
  ∃ r m v e, m+1≤k ∧ Witness (restrict E (inc t)) A r m v e ∧
    x=(r, v (if last then m else 0))

theorem endRole (E : Edge P V) (A : P → P → Prop) (k : Nat) (last : Bool) :
    role E A k (endAt E A k last) := by
  intro t h r m v e size w
  apply h (r,v (if last then m else 0)) _ ⟨r,m,v,e,size,w,rfl⟩
  cases last
  · exact w.river.2.1
  exact w.river.2.2

def Caps (u : Rows P V) (ps : List P) (vs : List V) (n p T : Nat) :=
  ps.length≤p ∧ vs.length≤n ∧ u.length≤T ∧
    (∀ y∈ps, p*mass u Prod.fst y ≤ 2*T) ∧
    (∀ y∈vs, n*mass u Prod.snd y ≤ 2*T)

theorem choices {a : P × V → Y} {b : P × V → Z}
    (sys : Data E u ps vs) (mo : Mode o A) (pos : 0<T)
    (cap : Caps u ps vs n p T) (pd : 0<d) (left : ∀ x∈u, a x∈l)
    (right : ∀ x∈u, b x∈r) (wide : T≤16*u.length) (h : 32≤H)
    (fail : ¬ Clean o n p k T (H*(16*d*d))) :
    ∃ c, List.Sublist c u ∧ T<32*c.length ∧
      (∀ x∈c, Rich (critical (legal E A k)) a b l r d c x) ∧
      ∀ v, List.Sublist v u → ∀ hit, role E A k hit →
        H * count v (fun x => ¬Rich hit a b l r d v x)<T := by
  have small : ∀ t, List.Sublist t u → legal E A k t → H*(16*d*d*t.length)<T := by
    intro t w z
    apply Nat.lt_of_not_ge
    intro le
    rw [←Nat.mul_assoc] at le
    exact fail (clean sys mo cap.1 cap.2.1 (Nat.mul_pos (by omega)
      (Nat.mul_pos (Nat.mul_pos (by decide) pd) pd))
      pos cap.2.2.1 cap.2.2.2.1 cap.2.2.2.2 w le z)
  obtain ⟨c,t,cu,tu,cost,good,gc⟩ := core _ (empty E A k) sys.nd pd left right
  have j := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ h) (small t tu good)
  refine ⟨c,cu,by omega,gc,?_⟩
  intro v vu hit ok
  obtain ⟨w,wv,pay,z⟩ := pruneBad pd
    (fun x m => left x (vu.subset m)) (fun x m => right x (vu.subset m)) hit
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ pay) (small w (wv.trans vu) (ok w z))
end Bridge.Clean.Wing
