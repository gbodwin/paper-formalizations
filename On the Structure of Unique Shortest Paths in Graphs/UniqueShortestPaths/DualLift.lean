import UniqueShortestPaths.DualTwist

/-! A cyclic rematching of ordinary side occurrences. Part II.
Every surviving copy can reach every other after deleting a single
copy of a matched pair. -/
noncomputable section
namespace UniqueShortestPaths.Twist
open Transport
open scoped Classical
variable {p : ℕ} {I D : Type*} {a b : D → I} {w : D → ℕ}
  {i j : I} {z : ZMod p}

theorem circle (hp : p.Prime) {x : ZMod p} (hx : x ≠ 0)
    (T : ZMod p → Prop) {t : ZMod p} (ht : T t)
    (hk : ∀ y, T y → T (y + x)) (y : ZMod p) : T y := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have hu : IsUnit x := by
    rw [← ZMod.natCast_zmod_val x]
    rw [ZMod.isUnit_iff_coprime,Nat.coprime_comm,Nat.Prime.coprime_iff_not_dvd hp,← ZMod.natCast_eq_zero_iff,ZMod.natCast_zmod_val]
    exact hx
  have step (n : ℕ) : T (t + (n : ZMod p) * x) := by
    induction n with
    | zero => simpa using ht
    | succ n ih => simpa [add_mul,add_assoc] using hk _ ih
  obtain ⟨u,hu⟩ := hu
  have go := step ((y - t) * (↑u⁻¹ : ZMod p)).val
  rw [ZMod.natCast_zmod_val,← hu,mul_assoc,Units.inv_mul, mul_one] at go
  rwa [show t + (y - t) = y by abel] at go

theorem spread (hp : p.Prime) (T : ZMod p → Prop)
    (hz : T z) {t : ZMod p} (ht : T t) (hne : t ≠ z)
    {x y : ZMod p} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y)
    (a : ∀ s, T s → s ≠ z → T (s+x))
    (b : ∀ s, T s → s ≠ z → T (s+y)) : ∀ s, T s := by
  have before : T (z-x) := by
    by_contra hn
    have ha := circle hp hx (fun s => T s ∧ s ≠ z) (t := t) ⟨ht,hne⟩
      (fun s hs => ⟨a s hs.1 hs.2,fun eq => hn ((eq_sub_of_add_eq eq) ▸ hs.1)⟩) z
    exact ha.2 rfl
  have hzx : z-x ≠ z := by simpa using hx
  have hzy : z-x+y ≠ z := fun e => hxy (by calc
    x = z - (z-x) := by abel
    _ = (z-x+y) - (z-x) := by rw [e]
    _ = y := by abel)
  have hb : T (z+y) := by
    rw [show z+y = z-x+y+x by abel]
    exact a _ (b _ before hzx) hzy
  apply circle hp hy T hz
  intro s hs
  by_cases he : s = z
  · exact he.symm ▸ hb
  exact b s hs he

def Closed (a b : D → I) (w : D → ℕ) (i : I) (z : ZMod p)
    (A : I → ZMod p → Prop) :=
  A i z ∧ ∀ d x, A (a d) x → (a d,x) ≠ (i,z) → A (b d) (x + w d)

variable {A : I → ZMod p → Prop} {L : Charge D}

theorem arrive (h : Closed a b w i z A) (r : First a b i j L)
    (x : ZMod p) (hs : A j x) : A i (x + L w) := by
  induction r generalizing x with
  | stop => simpa
  | step d hd _ ih =>
    have hm := h.2 d x hs (fun he => hd (Prod.mk.inj he).1)
    simpa [take,add_assoc] using ih _ hm

theorem follow (h : Closed a b w i z A) (r : Trip a b i j L)
    (x : ZMod p) (hs : A j x) (he : (j,x) ≠ (i,z)) : A i (x + L w) := by
  obtain ⟨d,R,rfl,rr,rfl⟩ := r
  simpa [take,add_assoc] using arrive h rr _ (h.2 d x hs he)

theorem whole (hp : p.Prime) (hw : DistinctTrips a b w p) (h : Closed a b w i z A)
    (x : ZMod p) (hs : A j x) (he : (j,x) ≠ (i,z)) : ∀ y, A i y := by
  obtain ⟨L,R,r,s,_,_,hne⟩ := hw i j
  have hm : ∃ y, A i y ∧ y ≠ z := by
    by_cases hl : x + (L w : ZMod p) = z
    · exact ⟨_,follow h s x hs he,fun hr => hne (add_left_cancel (hl.trans hr.symm))⟩
    exact ⟨_,follow h r x hs he,hl⟩
  obtain ⟨t,ht,ht'⟩ := hm
  obtain ⟨M,N,hm,hn,hx,hy,hxy⟩ := hw i i
  exact spread hp _ h.1 ht ht' hx hy hxy
    (fun u hh hu => follow h hm u hh (fun e => hu (Prod.mk.inj e).2))
    (fun u hh hu => follow h hn u hh (fun e => hu (Prod.mk.inj e).2))

/-- Strong connectivity after deleting an arbitrary vertex, formulated
using forward-closed subsets of the surviving vertices. -/
def Robust (a b : D → I) :=
  ∀ (v : I) (A : Set I), (∀ d, a d ∈ A → a d ≠ v → b d ≠ v → b d ∈ A) →
  ∀ x ∈ A, x ≠ v → ∀ y, y ≠ v → y ∈ A

def src (a : D → I) (p : ℕ) (e : D × ZMod p) := (a e.1,e.2)
def dst (b : D → I) (p : ℕ) (w : D → ℕ) (e : D × ZMod p) := (b e.1,e.2 + w e.1)

theorem survive (hp : p.Prime) (hf : DistinctTrips a b w p)
    (hr : DistinctTrips b a w p) : Robust (src a p) (dst b p w) := by
  rintro ⟨i,z⟩ T h ⟨j,x⟩ hx he ⟨k,y⟩ hy
  let A := fun l s => (l,s) ∈ T ∨ (l,s) = (i,z)
  have ha : Closed a b w i z A := by
    refine ⟨.inr rfl,?_⟩
    intro d s hs he'
    by_cases eq : (b d,s + (w d : ZMod p)) = (i,z)
    · exact .inr eq
    exact .inl (h (d,s) (hs.resolve_right he') he' eq)
  by_contra hn
  let B := fun l (s : ZMod p) => (l,-s) ∉ T ∨ (l,-s) = (i,z)
  have hb : Closed b a w i (-z) B := by
    refine ⟨.inr (by simp),?_⟩
    intro d s hs he'
    have neq : (b d,-s) ≠ (i,z) := by simpa [Prod.ext_iff,neg_eq_iff_eq_neg] using he'
    by_cases eq : (a d,-(s + (w d : ZMod p))) = (i,z)
    · exact .inr eq
    left
    intro hh
    have hd : dst b p w (d,-(s+(w d : ZMod p))) = (b d,-s) := by
      unfold dst; dsimp; congr 1; abel
    exact (hs.resolve_right neq) (hd ▸ h (d,-(s+(w d : ZMod p))) hh eq
      (by rwa [hd]))
  let : NeZero p := ⟨hp.ne_zero⟩
  let : Fact p.Prime := ⟨hp⟩
  have forward := whole hp hf ha x (j := j) (.inl hx) he (z+1)
  have back := whole hp hr hb (-y) (j := k) (.inl (by simpa using hn))
    (by simpa using hy) (-(z+1))
  simp [A] at forward
  simp [B] at back
  exact back forward

structure Clean (a b : D → I) : Prop where
  loopless : ∀ d, a d ≠ b d
  unique : ∀ d e, a d = a e → b d = b e → d = e
  robust : Robust a b

theorem clean (hp : p.Prime) (hn : ∀ d, (w d : ZMod p) ≠ 0)
    (hu : Function.Injective (fun d => (w d : ZMod p)))
    (hf : DistinctTrips a b w p) (hr : DistinctTrips b a w p) :
    Clean (src a p) (dst b p w) := by
  refine ⟨?_,?_,survive hp hf hr⟩
  · rintro ⟨d,s⟩ eq
    exact hn d (add_left_cancel ((Prod.mk.inj eq).2.symm.trans (add_zero s).symm))
  rintro ⟨d,x⟩ ⟨e,y⟩ h1 h2
  have hxy : x = y := (Prod.mk.inj h1).2
  subst y
  exact Prod.ext (hu (add_left_cancel (Prod.mk.inj h2).2)) rfl

variable [Fintype D] [Fintype I]

theorem rematch (h : Irreducible a b) (ha : Branch a) (hb : Branch b) :
    ∃ (p : ℕ) (w : D → ℕ), p.Prime ∧ Clean (src a p) (dst b p w) := by
  obtain ⟨p,w,hp,hn,hu,hf,hr⟩ := choose h ha hb
  exact ⟨p,w,hp,clean hp hn hu hf hr⟩

end UniqueShortestPaths.Twist
end


/-! Implement the cyclic rematching on the actual ordered side positions.
No endpoint pairing, path or terminal changes. -/
noncomputable section
namespace UniqueShortestPaths.Twist
open Transport
open scoped Classical
variable {I V : Type*} {P Q : I → Path V}

def spine (P : I → Path V) (d : Side P) := d.1
def partner (m : Pairing P Q) (d : Side P) := (m.matchSide d).1

def expand (P : I → Path V) (p : ℕ) (x : I × ZMod p) := P x.1

def locate (P : I → Path V) (p : ℕ) : Side (expand P p) ≃ Side P × ZMod p where
  toFun d := (⟨d.1.1,d.2⟩,d.1.2)
  invFun x := ⟨(x.1.1,x.2),x.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def shifted (m : Pairing P Q) (p : ℕ) (w : Side P → ℕ) :
    Side P × ZMod p ≃ Side Q × ZMod p where
  toFun x := (m.matchSide x.1,x.2 + w x.1)
  invFun y := (m.matchSide.symm y.1,y.2 - w (m.matchSide.symm y.1))
  left_inv x := by simp
  right_inv y := by simp

def rematched (m : Pairing P Q) (p : ℕ) (w : Side P → ℕ) :
    Pairing (expand P p) (expand Q p) where
  start x := m.start x.1
  finish x := m.finish x.1
  matchSide := (locate P p).trans ((shifted m p w).trans (locate Q p).symm)
  same d := m.same ((locate P p d).1)

theorem step_out (h : ∀ i, 3 ≤ (P i).nodes.length) : Branch (spine P) := by
  intro i
  have hi := h i
  rw [Path.nodes_count] at hi
  refine ⟨⟨i,⟨0,by omega⟩⟩,⟨i,⟨1,by omega⟩⟩,rfl,rfl,?_⟩
  intro he
  exact Nat.zero_ne_one (congrArg (fun x : Side P => x.2.val) he)

theorem step_in (m : Pairing P Q) (h : ∀ i, 3 ≤ (Q i).nodes.length) :
    Branch (partner m) := by
  intro i
  obtain ⟨d,e,hd,he,hne⟩ := step_out h i
  refine ⟨m.matchSide.symm d,m.matchSide.symm e,?_,?_,fun eq =>
    hne (m.matchSide.symm.injective eq)⟩
  · simpa [partner,spine] using hd
  simpa [partner,spine] using he

theorem clean_pair [Fintype I] (m : Pairing P Q)
    (hir : Irreducible (spine P) (partner m))
    (hl : ∀ i, 3 ≤ (P i).nodes.length) (hr : ∀ i, 3 ≤ (Q i).nodes.length) :
    ∃ (p : ℕ) (w : Side P → ℕ), p.Prime ∧
      Clean (spine (expand P p)) (partner (rematched m p w)) := by
  obtain ⟨p,w,hp,h⟩ := rematch hir (step_out hl) (step_in m hr)
  refine ⟨p,w,hp,fun d => h.loopless (locate P p d),?_,?_⟩
  · exact fun d e h₁ h₂ => (locate P p).injective (h.unique _ _ h₁ h₂)
  intro v A ha
  apply h.robust v A
  intro d
  exact ha ((locate P p).symm d)

end UniqueShortestPaths.Twist
end


/-! The equal-cost alternatives on a robust dual.
A loss vanishing on every balanced weighting is a potential difference.
Its only possible positive steps leave one specified pair, so this
potential is constant on every other pair. -/
noncomputable section
namespace UniqueShortestPaths.Twist
open Transport Finset
open scoped Classical
variable {I D : Type*} {a b : D → I}

theorem Clean.irred (h : Clean a b) (ha : Branch a) : Irreducible a b := by
  rintro A ⟨x,hx⟩ hk y
  by_contra hy
  obtain ⟨d,_,hd,_,_⟩ := ha y
  have hm : b d ∉ A := fun hy' => hy (hd ▸ hk d hy')
  have hne : y ≠ b d := hd ▸ h.loopless d
  have hnx : x ≠ b d := by rintro rfl; exact hm hx
  exact h.robust (b d) Aᶜ (fun e hh _ _ ha' => hh (hk e ha')) y hy hne x hnx hx

def mark (a : D → I) (i : I) (d : D) := if a d = i then (1 : ℕ) else 0

theorem constant_off {t : I → ℤ} (h : Robust a b) {i : I}
    (ht : ∀ d, a d ≠ i → t (a d) ≤ t (b d)) {x y : I}
    (hx : x ≠ i) (hy : y ≠ i) : t x ≤ t y :=
  h i {j | t x ≤ t j} (fun d hh hn _ => le_trans hh (ht d hn)) x (show t x ≤ t x from le_rfl) hx y hy

theorem classify (h : Clean a b) (ha : Branch a) (hb : Branch b) (i : I)
    (c : D → ℕ) (t : I → ℤ)
    (ht : ∀ d, t (a d) - t (b d) = (mark a i d : ℤ) - c d) :
    c = mark a i ∨ c = mark b i := by
  have le (d : D) (hn : a d ≠ i) : t (a d) ≤ t (b d) := by
    have hh := ht d
    simp [mark,hn] at hh
    omega
  obtain ⟨d,_,hd,_,_⟩ := ha i
  obtain ⟨e,_,he,_,_⟩ := hb i
  have hy : b d ≠ i := fun eq => h.loopless d (hd.trans eq.symm)
  have hz : a e ≠ i := fun eq => h.loopless e (eq.trans he.symm)
  have eq (x : I) (hn : x ≠ i) : t x = t (b d) :=
    le_antisymm (constant_off h.robust le hn hy) (constant_off h.robust le hy hn)
  have h₁ := ht d
  simp [mark,hd] at h₁
  have h₂ := le e hz
  rw [he,eq _ hz] at h₂
  by_cases heq : t i = t (b d)
  · left
    have co (x : I) : t x = t (b d) := by
      by_cases hh : x = i
      · rwa [hh]
      exact eq x hh
    funext s
    have h₃ := ht s
    rw [co (a s),co (b s)] at h₃
    omega
  right
  have one : t i = t (b d) + 1 := by omega
  have val (x : I) : t x = t (b d) + if x = i then 1 else 0 := by
    split
    · rename_i e'; rwa [e']
    rename_i hn
    simpa using eq x hn
  funext s
  have h₃ := ht s
  rw [val (a s),val (b s)] at h₃
  simp only [mark] at *
  split_ifs at h₃ ⊢ <;> omega

variable [Fintype D]

def cost (w c : D → ℕ) := ∑ d, c d * w d

def charge (a : D → I) (i : I) (c : D → ℕ) : Charge D where
  toFun w := (cost w (mark a i) : ℤ) - cost w c
  map_zero' := by simp [cost]
  map_add' u v := by simp [cost,mul_add,sum_add_distrib]; ring

theorem cost_unit (d : D) (c : D → ℕ) : cost (unit d) c = c d := by
  simp [cost,unit]

theorem separates (h : Clean a b) (ha : Branch a) (hb : Branch b) (i : I)
    (c : D → ℕ) (hne : c ≠ mark a i ∧ c ≠ mark b i) :
    ∃ w, Balanced a b w ∧ charge a i c w ≠ 0 := by
  by_contra! hz
  obtain ⟨t,ht⟩ := potential (h.irred ha) i (charge a i c) hz
  have eq := classify h ha hb i c t (fun d => by simpa [charge,cost_unit] using ht d)
  exact eq.elim hne.1 hne.2


def Exact (a b : D → I) (w : D → ℕ) :=
  ∀ i c, cost w c = cost w (mark a i) → c = mark a i ∨ c = mark b i

/-- Make all relevant rivals finite in advance. The coefficient of v
dominates the total mass of the perturbation, so every equal-cost count
is bounded by the sum of v, independently of the perturbation. -/
theorem count_bound {w v : D → ℕ} {k : ℕ} (hv : ∀ d, 0 < v d) (hk : ∑ d, w d < k)
    (i : I) (c : D → ℕ) (he : cost (k • v + w) c = cost (k • v + w) (mark a i))
    (d : D) : c d ≤ ∑ e, v e := by
  have h1 : k * c d ≤ cost (k • v + w) c := by
    rw [mul_comm]
    refine le_trans (Nat.mul_le_mul_left (c d) ?_)
      (single_le_sum (f := fun e => c e * (k • v + w) e) (fun _ _ => Nat.zero_le _) (mem_univ d))
    exact le_trans (Nat.le_mul_of_pos_right _ (hv d)) (Nat.le_add_right _ _)
  have h2 : cost (k • v + w) (mark a i) ≤ ∑ e, (k * v e + w e) := by
    apply sum_le_sum
    intro e _
    simp [mark]
    split <;> simp
  rw [sum_add_distrib,← mul_sum] at h2
  rw [he] at h1
  by_contra! hn
  have hh := Nat.mul_le_mul_left k hn
  rw [Nat.mul_succ] at hh
  omega

variable [Fintype I]

theorem weights (h : Clean a b) (ha : Branch a) (hb : Branch b) :
    ∃ w, Balanced a b w ∧ (∀ d, 0 < w d) ∧ Exact a b w := by
  obtain ⟨v,hv,hbal⟩ := positive a b (h.irred ha)
  let n := (∑ d, v d) + 1
  let counts := fun r : D → Fin n => fun d => (r d).val
  let C := {x : I × (D → Fin n) // counts x.2 ≠ mark a x.1 ∧ counts x.2 ≠ mark b x.1}
  let L := fun x : C => charge a x.val.1 (counts x.val.2)
  obtain ⟨w,hw,hp,hs⟩ := avoid (h.irred ha) L
    (fun x => separates h ha hb _ _ x.property) univ
  let k := (∑ d, w d) + (∑ x, (L x w).natAbs) + 1
  have hk : (∑ d, w d) < k := by unfold k; omega
  refine ⟨k • v + w, (Balanced.mul (show Balanced a b v from hbal) k).add hw,
    fun d => Nat.add_pos_right _ (hp d),?_⟩
  intro i c eq
  by_contra! hn
  let r : D → Fin n := fun d => ⟨c d,Nat.lt_succ_of_le (count_bound hv hk i c eq d)⟩
  let x : C := ⟨(i,r),hn⟩
  have hz : L x (k • v + w) = 0 := sub_eq_zero.mpr (congrArg Nat.cast eq.symm)
  rw [map_add,map_nsmul,nsmul_eq_mul] at hz
  by_cases hy : L x v = 0
  · rw [hy,mul_zero,zero_add] at hz
    exact hs x (mem_univ _) hz
  have lo := single_le_sum (f := fun j => (L j w).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ x)
  have hi := Nat.le_mul_of_pos_right k (Int.natAbs_pos.mpr hy)
  have e := congrArg Int.natAbs (eq_neg_of_add_eq_zero_left hz)
  rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_neg] at e
  unfold k at *
  omega

end UniqueShortestPaths.Twist
