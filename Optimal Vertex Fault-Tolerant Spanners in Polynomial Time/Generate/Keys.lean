import Generate.Contacts

namespace PolynomialVFT.Generate

def serial (p : ℕ) [NeZero p] : ZMod p ≃ Fin p where
  toFun a := ⟨a.val,a.val_lt⟩
  invFun i := i.val
  left_inv a := ZMod.natCast_zmod_val a
  right_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)

def combine {A B : Type} {p r : ℕ} (e : A ≃ Fin p) (d : B ≃ Fin r) :
    A × B ≃ Fin (p*r) := (e.prodCongr d).trans finProdFinEquiv

theorem unpack {A B : Type} {p r : ℕ} (e : A ≃ Fin p) (d : B ≃ Fin r)
    (j : A × B) (hr : 0 < r) :
    (combine e d j).val / r = (e j.1).val ∧ (combine e d j).val % r = (d j.2).val := by
  change (finProdFinEquiv (e j.1,d j.2)).val / r = _ ∧
    (finProdFinEquiv (e j.1,d j.2)).val % r = _
  simp only [finProdFinEquiv_apply_val,Nat.add_mul_div_left _ _ hr,
    Nat.add_mul_mod_self_left,Nat.div_eq_of_lt (d j.2).isLt,
    Nat.mod_eq_of_lt (d j.2).isLt,zero_add,and_self]

def index (p r : ℕ) [NeZero p] [NeZero r] : Keys p r ≃ Fin (p*(r*(r*r))) :=
  combine (serial p) (combine (serial r) (combine (serial r) (serial r)))

/-- Numeric keys. The six quotients and remainders use the three suffix lengths
r³, r², r, computed once at initialization. -/
def two (p r q L d s : ℕ) : Plan :=
  let t := r*r
  let u := r*t
  ⟨p*u,q,s+3,fun i x =>
    let j := i%u
    let k := j%t
    let z := evaluateKey p r q L d (i/u) (j/t) (k/r) (k%r) x
    (z.1,z.2+6)⟩

def general (f L : ℕ) : Plan :=
  let q := 8*f
  let p := search (4*q*1*L)
  let r := search (8*q*1*stages L)
  two p.1 r.1 q L (stages L) (p.2+r.2)

def single (p D s : ℕ) : Plan := ⟨p,p,s,fun i x => horner p i D x⟩

def fastPlan (f D : ℕ) : Plan :=
  let p := search (4*f*D)
  single p.1 D p.2

variable {p r : ℕ} [NeZero p] [NeZero r]

theorem recover (q L d s : ℕ) (j : Keys p r) (x : ℕ) :
    ((two p r q L d s).eval (index p r j).val x).1 =
      (evaluateKey p r q L d j.1.val j.2.1.val j.2.2.1.val j.2.2.2.val x).1 := by
  have hr := NeZero.pos r
  have h := unpack (serial p) (combine (serial r) (combine (serial r) (serial r))) j (by positivity)
  have h' := unpack (serial r) (combine (serial r) (serial r)) j.2 (by positivity)
  have h'' := unpack (serial r) (serial r) j.2.2 hr
  simp only [two,index,h.1,h.2,h'.1,h'.2,h''.1,h''.2]
  rfl

theorem two_ops (p r q L d s i x : ℕ) :
    ((two p r q L d s).eval i x).2 = 5*L + 5*d + 13 := by
  simp only [two,eval_ops]

def Ready (g : Plan) (f W : ℕ) : Prop :=
  g.q ≤ 8*f*W ∧ g.setup ≤ 1024*W*g.keys*f ∧
  ∀ i x, (g.eval i x).2 ≤ 40*W

theorem cost_prime {m : ℕ} (hm : m ≠ 0) :
    (search m).2 ≤ 2*m*(search m).1 := by
  obtain ⟨_,hl,_,hu⟩ := find_prime m hm
  exact hu.trans (Nat.mul_le_mul_left _ hl.le)

theorem ready_fast {f D : ℕ} (hf : 1 ≤ f) (hd : 1 ≤ D) :
    Ready (fastPlan f D) f D := by
  obtain ⟨_,_,hu,_⟩ := find_prime (4*f*D) (by positivity)
  unfold Ready fastPlan single
  refine ⟨by dsimp; nlinarith only [hu], (cost_prime (by positivity)).trans ?_, fun i x => ?_⟩
  · dsimp
    nlinarith only [Nat.zero_le (f*D*(search (4*f*D)).1)]
  · simp only [horner_ops]
    omega

theorem ready_general {f L : ℕ} (hf : 1 ≤ f) (hl : 1 ≤ L) :
    Ready (general f L) f L := by
  let m := 4*(8*f)*1*L
  let t := 8*(8*f)*1*stages L
  let a := (search m).1
  let b := (search t).1
  let K := a*(b*(b*b))
  have hs : 1 ≤ stages L := by unfold stages; omega
  have h3 : stages L ≤ 3*L := by unfold stages; have := Nat.log_le_self 2 L; omega
  have hm : 0 < m := by unfold m; positivity
  have ht : 0 < t := by unfold t; positivity
  have ha : 0 < a := hm.trans (find_prime m hm.ne').2.1
  have hb : 0 < b := ht.trans (find_prime t ht.ne').2.1
  have hka : a ≤ K := Nat.le_mul_of_pos_right _ (by positivity)
  have hkb : b ≤ K := (Nat.le_mul_of_pos_right b (show 0 < b*b by positivity)).trans
    (Nat.le_mul_of_pos_left _ ha)
  have hk : 0 < L*K*f := by unfold K; positivity
  refine ⟨Nat.le_mul_of_pos_right _ hl,?_,fun i x => ?_⟩
  · change (search m).2+(search t).2+3 ≤ 1024*L*K*f
    have e1 := (cost_prime hm.ne').trans (Nat.mul_le_mul_left _ hka)
    have e2 := (cost_prime ht.ne').trans (Nat.mul_le_mul_left _ hkb)
    unfold m at e1
    unfold t at e2
    nlinarith only [hk,e1,e2,Nat.mul_le_mul_left (f*K) h3]
  · dsimp only [general]
    rw [two_ops]
    omega

end PolynomialVFT.Generate
