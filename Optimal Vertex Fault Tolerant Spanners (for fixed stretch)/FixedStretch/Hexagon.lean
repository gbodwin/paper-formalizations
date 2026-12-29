import FixedStretch.Quadrangle

/-! A five-coordinate incidence construction over odd prime fields.
The two scalar invariants below determine the slope of the first line
on any non-backtracking five-step path from a point to a given line. -/
namespace FixedStretch.Hex
open SimpleGraph Sum VFTSpanners
attribute [local instance] Classical.propDecidable
abbrev Vec (F : Type) := F × F × F × F × F
variable {F : Type} [Field F]

def x (p : Vec F) := p.1
def y (p : Vec F) := p.2.1
def z (p : Vec F) := p.2.2.1
def w (p : Vec F) := p.2.2.2.1
def t (p : Vec F) := p.2.2.2.2

def pairing (p q : Vec F) := x p*w q - 3*y p*z q + 3*z p*y q - w p*x q
def vel (p : Vec F) (a : F) := x p*a^3 - 3*y p*a^2 + 3*z p*a - w p

def move (p : Vec F) (a u : F) : Vec F :=
  (x p+u, y p+u*a, z p+u*a^2, w p+u*a^3, t p+u*vel p a)

def line (p : Vec F) (a : F) : Vec F :=
  (a,y p-x p*a,z p-x p*a^2,w p-x p*a^3,t p-x p*vel p a)

def onLine (p l : Vec F) := line p (x l) = l

theorem movement {p q l : Vec F} (hp : onLine p l) (hq : onLine q l) :
    move p (x l) (x q-x p) = q := by
  have he : line p (x l) = line q (x l) := hp.trans hq.symm
  have hy := congrArg y he
  have hz := congrArg z he
  have hw := congrArg w he
  have ht := congrArg t he
  change y p - x p*x l = y q - x q*x l at hy
  change z p - x p*x l^2 = z q - x q*x l^2 at hz
  change w p - x p*x l^3 = w q - x q*x l^3 at hw
  change t p - x p*vel p (x l) = t q - x q*vel q (x l) at ht
  have hv : vel p (x l) = vel q (x l) := by
    unfold vel
    linear_combination -3*(x l)^2*hy + 3*x l*hz - hw
  rw [← hv] at ht
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · exact add_sub_cancel _ _
  · change y p + _ = y q
    linear_combination hy
  · change z p + _ = z q
    linear_combination hz
  · change w p + _ = w q
    linear_combination hw
  · change t p + _ = t q
    linear_combination ht

theorem step_nonzero {p q l : Vec F} (hp : onLine p l) (hq : onLine q l)
    (hne : p ≠ q) : x q - x p ≠ 0 := by
  intro he
  have h := movement hp hq
  rw [he,show move p (x l) 0 = p by simp [move,x,y,z,w,t]] at h
  exact hne h

theorem slope_ne {p a b : Vec F} (ha : onLine p a) (hb : onLine p b)
    (hne : a ≠ b) : x a ≠ x b := by
  intro h
  exact hne (ha.symm.trans ((congrArg (line p) h).trans hb))

theorem square : NoSquare (onLine (F := F)) := by
  intro p q a b pa qa qb pb hpq
  have h := congrArg y (movement pa qa)
  have h' := congrArg y (movement pb qb)
  change y p + (x q-x p)*x a = y q at h
  change y p + (x q-x p)*x b = y q at h'
  by_contra hn
  exact slope_ne pa pb hn (mul_left_cancel₀ (step_nonzero pa qa hpq)
    (add_left_cancel (h.trans h'.symm)))

def Y (p q : Vec F) (c : F) := y q-y p-c*(x q-x p)
def Z (p q : Vec F) (c : F) := z q-z p-2*c*(y q-y p)+c^2*(x q-x p)
def W (p q : Vec F) (c : F) := w q-w p-3*c*(z q-z p)+3*c^2*(y q-y p)-c^3*(x q-x p)
def T (p q : Vec F) (c : F) := t q-t p-pairing p q+(x q-x p)*W p q c
def K (p q : Vec F) (c : F) := T p q c-Y p q c*Z p q c
def J (p q : Vec F) (c : F) := Y p q c*W p q c-Z p q c^2

theorem invariant (p q : Vec F) (c h : F) :
    K p (move q c h) c = K p q c ∧ J p (move q c h) c = J p q c := by
  have hy : Y p (move q c h) c = Y p q c := by
    simp only [Y,move,x,y]; ring
  have hz : Z p (move q c h) c = Z p q c := by
    simp only [Z,move,x,y,z]; ring
  have hw : W p (move q c h) c = W p q c := by
    simp only [W,move,x,y,z,w]; ring
  have ht : T p (move q c h) c = T p q c := by
    unfold T
    rw [hw]
    simp only [pairing,W,move,vel,x,y,z,w,t]; ring
  simp only [K,J,hy,hz,hw,ht,and_self]

theorem along {q r l : Vec F} (p : Vec F) (hq : onLine q l) (hr : onLine r l) :
    K p r (x l) = K p q (x l) ∧ J p r (x l) = J p q (x l) := by
  have h := invariant p q (x l) (x r-x q)
  rw [movement hq hr] at h
  exact h

set_option maxHeartbeats 800000 in
theorem two_steps (p : Vec F) (a b c u v : F) :
    let q := move (move p a u) b v
    K p q c = 2*u*v*(b-c)*(b-a)^2 ∧
    2*J p q c = (a-c)*K p q c := by
  dsimp only
  have h : K p (move (move p a u) b v) c = 2*u*v*(b-c)*(b-a)^2 := by
    simp only [K,T,pairing,Y,Z,W,move,vel,x,y,z,w,t]
    ring
  refine ⟨h,?_⟩
  rw [h]
  simp only [J,Y,Z,W,move,x,y,z,w]
  ring

theorem five (h2 : (2 : F) ≠ 0) {p q r a b c : Vec F}
    (pa : onLine p a) (qa : onLine q a) (qb : onLine q b) (rb : onLine r b)
    (_rc : onLine r c) (pq : p ≠ q) (qr : q ≠ r) (ab : a ≠ b) (bc : b ≠ c) :
    K p r (x c) ≠ 0 ∧ 2*J p r (x c) = (x a-x c)*K p r (x c) := by
  have h := two_steps p (x a) (x b) (x c) (x q-x p) (x r-x q)
  dsimp only at h
  rw [movement pa qa,movement qb rb] at h
  refine ⟨?_,h.2⟩
  rw [h.1]
  exact mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero h2 (step_nonzero pa qa pq)) (step_nonzero qb rb qr))
    (sub_ne_zero.mpr (slope_ne rb _rc bc))) (pow_ne_zero _ (sub_ne_zero.mpr (slope_ne qb qa ab.symm)))

theorem three {p q a : Vec F} (pa : onLine p a) (qa : onLine q a) (c : F) :
    K p q c = 0 := by
  have h := (two_steps p (x a) c c (x q-x p) 0).1
  rw [movement pa qa,show move q c 0 = q by simp [move,x,y,z,w,t]] at h
  simpa using h

abbrev graph (F : Type) [Field F] := incidence (onLine (F := F))

private theorem nextR {u : Vec F} {v : Vec F ⊕ Vec F} (h : (graph F).Adj (inl u) v) :
    ∃ a, v = inr a ∧ onLine u a := by
  cases v with
  | inl _ => exact False.elim h
  | inr a => exact ⟨a,rfl,h⟩

private theorem nextL {u : Vec F} {v : Vec F ⊕ Vec F} (h : (graph F).Adj (inr u) v) :
    ∃ a, v = inl a ∧ onLine a u := by
  cases v with
  | inr _ => exact False.elim h
  | inl a => exact ⟨a,rfl,h⟩

set_option maxHeartbeats 800000 in
private theorem left_cycle (h2 : (2 : F) ≠ 0) (p : Vec F)
    (s : (graph F).Walk (inl p) (inl p)) (hs : s.IsCycle) : 10 < s.length := by
  have h5 := girth_four _ square _ s hs
  by_contra! h10
  have step : ∀ i, i < s.length → (graph F).Adj (s.getVert i) (s.getVert (i+1)) :=
    fun _ h => s.adj_getVert_succ h
  have inj : ∀ i j, 1 ≤ i → i ≤ s.length → 1 ≤ j → j ≤ s.length → i ≠ j →
      s.getVert i ≠ s.getVert j :=
    fun _ _ a b c d h e => h (hs.getVert_injOn ⟨a,b⟩ ⟨c,d⟩ e)
  have e0 := step 0 (by omega)
  rw [s.getVert_zero] at e0
  obtain ⟨a,ea,pa⟩ := nextR e0
  have e1 := step 1 (by omega)
  rw [ea] at e1
  obtain ⟨q,eq,qa⟩ := nextL e1
  have e2 := step 2 (by omega)
  rw [eq] at e2
  obtain ⟨b,eb,qb⟩ := nextR e2
  have e3 := step 3 (by omega)
  rw [eb] at e3
  obtain ⟨r,er,rb⟩ := nextL e3
  have e4 := step 4 (by omega)
  rw [er] at e4
  obtain ⟨c,ec,rc⟩ := nextR e4
  have close := s.getVert_length
  have hpq : p ≠ q := by
    have h := inj s.length 2 (by omega) le_rfl (by omega) (by omega) (by omega)
    simpa [close,eq] using h
  have hqr : q ≠ r := by
    have h := inj 2 4 (by omega) (by omega) (by omega) (by omega) (by omega)
    simpa [eq,er] using h
  have hab : a ≠ b := by
    have h := inj 1 3 (by omega) (by omega) (by omega) (by omega) (by omega)
    simpa [ea,eb] using h
  have hbc : b ≠ c := by
    have h := inj 3 5 (by omega) (by omega) (by omega) (by omega) (by omega)
    simpa [eb,ec] using h
  obtain ⟨hk,hj⟩ := five h2 pa qa qb rb rc hpq hqr hab hbc
  have h6 : 5 < s.length := by
    by_contra! h
    rw [show s.length = 5 by omega] at close
    simp [close] at ec
  have e5 := step 5 h6
  rw [ec] at e5
  obtain ⟨u,eu,uc⟩ := nextL e5
  have h7 : 6 < s.length := by
    by_contra! h
    rw [show s.length = 6 by omega] at close
    have he : u = p := Sum.inl.inj (eu.symm.trans close)
    subst u
    exact hk ((along p rc uc).1.symm.trans (three pa pa _))
  have e6 := step 6 h7
  rw [eu] at e6
  obtain ⟨d,ed,ud⟩ := nextR e6
  have h8 : 7 < s.length := by
    by_contra! h
    rw [show s.length = 7 by omega] at close
    simp [close] at ed
  have e7 := step 7 h8
  rw [ed] at e7
  obtain ⟨v,ev,vd⟩ := nextL e7
  have h9 : 8 < s.length := by
    by_contra! h
    rw [show s.length = 8 by omega] at close
    have he : v = p := Sum.inl.inj (ev.symm.trans close)
    subst v
    exact hk ((along p rc uc).1.symm.trans (three vd ud _))
  have e8 := step 8 h9
  rw [ev] at e8
  obtain ⟨e,ee,ve⟩ := nextR e8
  have h10' : 9 < s.length := by
    by_contra! h
    rw [show s.length = 9 by omega] at close
    simp [close] at ee
  have e9 := step 9 h10'
  rw [ee,show 9+1 = s.length by omega,close] at e9
  have pe : onLine p e := e9
  have hpv : p ≠ v := by
    have h := inj s.length 8 (by omega) le_rfl (by omega) (by omega) (by omega)
    simpa [close,ev] using h
  have hvu : v ≠ u := by
    have h := inj 8 6 (by omega) (by omega) (by omega) (by omega) (by omega)
    simpa [ev,eu] using h
  have hed : e ≠ d := by
    have h := inj 9 7 (by omega) (by omega) (by omega) (by omega) (by omega)
    simpa [ee,ed] using h
  have hdc : d ≠ c := by
    have h := inj 7 5 (by omega) (by omega) (by omega) (by omega) (by omega)
    simpa [ed,ec] using h
  have hae : a ≠ e := by
    have h := inj 1 9 (by omega) (by omega) (by omega) (by omega) (by omega)
    simpa [ea,ee] using h
  have hj' := (five h2 pe ve vd ud uc hpv hvu hed hdc).2
  rw [(along p rc uc).1,(along p rc uc).2] at hj'
  exact slope_ne pa pe hae (sub_left_inj.mp (mul_right_cancel₀ hk (hj.symm.trans hj')))

theorem girth_ten (h2 : (2 : F) ≠ 0) : HighGirth (graph F) 10 := by
  classical
  intro a s hs
  cases a with
  | inl p => exact left_cycle h2 p s hs
  | inr l =>
    have h : ∃ p, inl p ∈ s.support := by
      cases s with
      | nil => exact (hs.ne_nil rfl).elim
      | cons h q =>
        obtain ⟨p,rfl,_⟩ := nextL h
        exact ⟨p,by simp [q.start_mem_support]⟩
    obtain ⟨p,hp⟩ := h
    have ht := left_cycle h2 p (s.rotate _ hp) (hs.rotate hp)
    rwa [Walk.length_rotate] at ht

theorem hex_edges [Fintype F] : Fintype.card F ^ 6 ≤ (graph F).edgeFinset.card := by
  have h := count_incidences (onLine (F := F)) (T := Vec F × F)
    Prod.fst (fun z => line z.1 z.2) (fun _ => rfl)
    (fun _ _ hp hl => Prod.ext hp (congrArg x hl))
  simpa only [Vec,Fintype.card_prod,pow_succ,pow_zero,one_mul,mul_assoc] using h

theorem girth_five : GirthFamily 5 := by
  refine ⟨2^6,by decide,?_⟩
  intro N
  obtain ⟨p,hp,h⟩ := Nat.exists_infinite_primes (N+3)
  let _ : Fact p.Prime := ⟨h⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    have he := ZMod.val_natCast_of_lt (n := p) (a := 2) (by omega)
    norm_num at he
    intro hz
    rw [hz,ZMod.val_zero] at he
    contradiction
  have hn : N ≤ 2*p^5 := by have := Nat.le_self_pow (by decide : 5 ≠ 0) p; omega
  obtain ⟨G,hg,he⟩ := pad (graph (ZMod p)) (2*p^5) 10
    (by simp [Vec,Fintype.card_sum,Fintype.card_prod,ZMod.card]; exact le_of_eq (by ring))
    (girth_ten h2)
  have hm := hex_edges (F := ZMod p)
  rw [ZMod.card,he] at hm
  exact ⟨_,hn,G,hg,(le_of_eq (by ring : (2*p^5)^6 = 2^6*(p^6)^5)).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm 5))⟩

end FixedStretch.Hex

namespace FixedStretch

theorem confirmed (k : ℕ) (hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 5) :
    FamilyConclusion .vertex k ∧ FamilyConclusion .edge k := by
  have hg : GirthFamily k := by
    rcases hk with rfl|rfl|rfl|rfl
    · exact girth_one
    · exact girth_two
    · exact girth_three
    · exact Hex.girth_five
  exact ⟨theorems2_4 k (by omega) hg,theorems3_5 k (by omega) hg⟩

end FixedStretch
