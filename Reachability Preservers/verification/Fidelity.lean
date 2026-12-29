import ReachabilityPreservers
open Finset
namespace Contract
abbrev Edges (n : ℕ) := Finset (Fin n × Fin n)
variable {n : ℕ}
def path (E : Edges n) := Relation.ReflTransGen (fun u v => (u,v) ∈ E)
def valid (E H P : Edges n) := H ⊆ E ∧ ∀ z ∈ P, path E z.1 z.2 → path H z.1 z.2

theorem upper1 (E P : Edges n) (S : Finset (Fin n)) (hs : P ⊆ S ×ˢ univ) :
    ∃ H, valid E H P ∧ (H.card - 3*n)^2 ≤ n*P.card*S.card := by
  obtain ⟨H,h,b⟩ := ReachabilityPreservers.theorem_one E P S
    (fun _ hp => (mem_product.mp (hs hp)).1)
  rw [Fintype.card_fin] at b
  refine ⟨H,h,?_⟩
  rw [sq,mul_assoc]
  exact Nat.le_sqrt.mp (by omega)

theorem upper2 (E P : Edges n) :
    ∃ H, valid E H P ∧ (H.card - 6*n)^3 ≤ 12^3*(n*P.card)^2 := by
  by_cases z : P.card = 0
  · have : P = ∅ := card_eq_zero.mp z
    exact ⟨∅,by simp [valid,this],by simp⟩
  by_cases t : n = 0
  · have a := card_le_univ P
    subst n
    rw [Fintype.card_prod,Fintype.card_fin] at a
    omega
  obtain ⟨H,h,k,l,u,b⟩ := ReachabilityPreservers.theorem_two E P
  rw [Fintype.card_fin] at l u b
  have hk : 1 ≤ k := by
    by_contra! neg
    have : k = 0 := by omega
    rw [this] at u
    have : 0 < n*P.card := by positivity
    omega
  refine ⟨H,h,?_⟩
  calc
    _ ≤ (12*k^2)^3 := Nat.pow_le_pow_left (by
      have s : H.card - 6*n ≤ 3*(k+1)^2 := by omega
      nlinarith) _
    _ = 12^3*(k^3)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l _)

open ReachabilityPreservers in
theorem attain {p s : ℕ} (pos : 0 < RP (Fin n) p s) :
    ∃ (E P : Edges n) (S : Finset (Fin n)), P.card = p ∧ S.card = s ∧ P ⊆ S ×ˢ univ ∧
      ∀ H, valid E H P → RP (Fin n) p s ≤ H.card := by
  by_contra hn
  have h : Universal (Fin n) p s (RP (Fin n) p s - 1) := by
    intro E P S hp hs src
    by_contra hh
    refine hn ⟨E,P,S,hp,hs,fun z hz => mem_product.mpr ⟨src _ hz,mem_univ _⟩,fun H a => ?_⟩
    by_contra! h
    exact hh ⟨H,a,by omega⟩
  have z := rp_le h
  omega

theorem lower5 (d p : ℕ) (hd : 1 ≤ d) (hn : 2 ≤ n) (hp : 1 ≤ p) (cap : p ≤ n^2) :
    let r := d-1
    let C := (2*2^r*(r+1))^2 * 2^r * (36+16*4^r)
    ∃ E P : Edges n, P.card = p ∧ ∀ H, valid E H P →
      n^(2*d)*p^((d-1)*(d+1)) ≤ (C*H.card)^(d*(d+1)) := by
  have b := ReachabilityPreservers.theorem_thirteen (V := Fin n) d hd
    (by simpa using hn) hp (by simpa [sq] using cap)
  rw [Fintype.card_fin] at b
  have h : 0 < ReachabilityPreservers.RP (Fin n) p n := by
    by_contra! z
    have a : 0 < n^(2*d)*p^((d-1)*(d+1)) := by positivity
    rw [Nat.eq_zero_of_le_zero z,mul_zero,zero_pow (by positivity : d*(d+1) ≠ 0)] at b
    omega
  obtain ⟨E,P,_,e,_,_,low⟩ := attain h
  exact ⟨E,P,e,fun H h => b.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (low H h)) _)⟩

theorem lower6 (p s : ℕ) (hn : 2 ≤ n) (hp : 1 ≤ p) (hs : 1 ≤ s) (sn : s ≤ n)
    (cap : p ≤ s*n) (range : n^4*s^6 ≤ p^9) :
    ∃ (E P : Edges n) (S : Finset (Fin n)), P.card = p ∧ S.card = s ∧ P ⊆ S ×ˢ univ ∧
      ∀ H, valid E H P → n^4*p*s ≤ (180*H.card)^5 := by
  have b := ReachabilityPreservers.theorem_fifteen (V := Fin n)
    (by simpa using hn) hp hs (by simpa using sn) (by simpa using cap) (by simpa using range)
  rw [Fintype.card_fin] at b
  have h : 0 < ReachabilityPreservers.RP (Fin n) p s := by
    by_contra! z
    have a : 0 < n^4*p*s := by positivity
    rw [Nat.eq_zero_of_le_zero z,mul_zero,zero_pow (by decide : 5 ≠ 0)] at b
    omega
  obtain ⟨E,P,S,e,f,t,low⟩ := attain h
  exact ⟨E,P,S,e,f,t,fun H h => b.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (low H h)) _)⟩
end Contract

#print axioms Contract.upper1
#print axioms Contract.upper2
#print axioms Contract.lower5
#print axioms Contract.lower6

namespace Contract
open ReachabilityPreservers
variable {n : ℕ}
open scoped Classical

theorem fast (G P : Edges n) (S : Finset (Fin n)) (src : P ⊆ S ×ˢ univ)
    (hn : 2 ≤ n) (hp : 1 ≤ P.card) (c : ℕ) :
    let b := Nat.log 2 n + 1
    let k := (c+2)*b
    ∃ (r : Fin n → Fin n) (rank : Fin n → ℕ), Representatives G r ∧
      Ranked (dag G r) rank ∧ (∀ v, rank v < 2^b) ∧
      let D := dag G r
      let Y := Uniform.law (rename r P) (S.image r) rank b k D.card D
      0 < Y.card ∧ n^c * (Y.filter fun a => a.slow = true).card ≤ Y.card ∧
      ∀ a ∈ Y, (∃ H, Expansion G r a.graph H) ∧
        (∀ H, Expansion G r a.graph H →
          valid G H P ∧ H.card ≤ 6*RP (Fin n) P.card S.card ∧
          (H.card - 8*n)^2 ≤ 4*n*P.card*S.card) ∧
        (a.slow = false → a.charge ≤ (8*k+10*b+13)*G.card*S.card + 2*P.card) := by
  obtain ⟨r,rep⟩ := representatives G
  obtain ⟨t,dag',w⟩ := Uniform.rank_exists r rep
  obtain ⟨u,v,h⟩ := Uniform.theorem_nine G P S (fun _ hp => (mem_product.mp (src hp)).1)
    (by simpa using hn) hp c r rep t dag' w
  rw [Fintype.card_fin] at w u v h
  refine ⟨r,t,rep,dag',w,u,v,fun a ha => ?_⟩
  obtain ⟨_,e,f,b⟩ := h a ha
  refine ⟨e,fun H l => ?_,b⟩
  obtain ⟨p,q,s⟩ := f H l
  exact ⟨p,q,by
    apply (Nat.pow_le_pow_left (show H.card - 8*n ≤ 2*Nat.sqrt (n*(P.card*S.card)) by omega) 2).trans
    rw [mul_pow]
    have z := Nat.sqrt_le (n*(P.card*S.card))
    nlinarith⟩

theorem approximation [Nonempty (Fin n)] (G P A B H : Edges n) (C a d : ℕ)
    (opt : valid G H P ∧ ∀ J, valid G J P → H.card ≤ J.card)
    (small : H.card^7 < n^5 → valid G B P ∧ B.card ≤ C*Search.tuning n*H.card)
    (large : n^5 ≤ H.card^7 → A ⊆ G ∧
      (∀ z ∈ P, (univ.filter fun v => path G z.1 v ∧ path G v z.2).card < Search.tuning n →
        path G z.1 z.2 → path A z.1 z.2) ∧ A.card ≤ C*Search.tuning n*H.card)
    (hd : 0 < d) (factor : C^d ≤ a*n) :
    valid G (Search.solve G P A B) P ∧
    (Search.solve G P A B).card^(7*d) ≤ 128^d * (15^d*(a + d^d))^7 * n^(4*d+7) * H.card^(7*d) := by
  have services : Search.External G P A B H C := by
    unfold Search.External
    rw [Fintype.card_fin]
    refine ⟨fun m => ?_,small⟩
    obtain ⟨sub,t,b⟩ := large m
    exact ⟨⟨sub,t⟩,b⟩
  have q := Search.executable_ratio G P A B H C d a opt services hd (by simpa using factor)
  rw [Fintype.card_fin] at q
  exact q
end Contract
#print axioms Contract.fast
#print axioms Contract.approximation

open ReachabilityPreservers in
#eval IO.println (Search.solve (V := Fin 4) {(0,1),(1,2),(2,3),(0,0)}
  {(0,3)} ∅ {(0,0)}).card

namespace Contract
open ReachabilityPreservers
open scoped Classical
variable {n : ℕ}

theorem thin (E H P : Edges n) (ok : valid E H P) (k c : ℕ) :
    let Y := Thin.sample E P k c
    let l := Nat.log 2 n + 1
    0 < Y.card ∧
    (∀ A ∈ Y, A ⊆ E ∧ ∀ z ∈ P,
      (univ.filter fun v => path E z.1 v ∧ path E v z.2).card < k →
      path E z.1 z.2 → path A z.1 z.2) ∧
    n^c * (Y.filter fun A =>
      (2*l+1)*(k+(c+6)*l)*H.card < A.card).card ≤ Y.card := by
  have p := Thin.lemma_two (G := E) (H := H) (P := P) ok k c
  rw [Fintype.card_fin] at p
  exact p

theorem execution (G P : Edges n) (S : Finset (Fin n)) (hs : 0 < S.card)
    (src : P ⊆ S ×ˢ univ) (t : Fin n → ℕ) (dag : ∀ e ∈ G, t e.1 < t e.2)
    (width : ∀ v, t v < 2^bits n) (c : ℕ) :
    let b := bits n
    let k := (c+2)*b
    ∃ L : Service.Logs (Fin n) k, Service.Compatible G S L ∧
      let Y := Service.simulate P S t b L G.card G
      0 < Y.card ∧ n^c * (Y.filter fun a => a.slow = true).card ≤ Y.card ∧
      ∀ a ∈ Y, valid G a.graph P ∧ a.graph.card ≤ 2*RP (Fin n) P.card S.card ∧
      ∃ steps, Service.Timed P S t b L G a steps ∧
        (a.slow = false → a.charge + steps ≤ (10*k+10*b+13)*G.card*S.card + 2*P.card) := by
  let k := (c+2)*bits n
  have s : ∀ p ∈ P, p.1 ∈ S := fun _ h => (mem_product.mp (src h)).1
  have pos : 0 < Fintype.card (Fin n) := hs.trans_le (card_le_univ _)
  obtain ⟨L,l⟩ := Service.compatible_exists (G := G) (rank := t) dag S k
  have q := Uniform.chance_bound (G := G) (rank := t) dag width s c pos
  rw [Fintype.card_fin] at q
  have eq := Service.same_law (G := G) (rank := t) dag s hs (bits n) L l G.card
  refine ⟨L,l,?_⟩
  dsimp only
  rw [eq]
  refine ⟨q.1,q.2,fun a h => ?_⟩
  obtain ⟨v,b,_⟩ := Uniform.sound (G := G) (rank := t) dag width s hs k _ rfl a h
  exact ⟨v,b,Service.clock_bound (G := G) (rank := t) hs dag s width l a (by rw [eq]; exact h)⟩

theorem alternative [Nonempty (Fin n)] (E P H : Edges n)
    (opt : valid E H P ∧ ∀ J, valid E J P → H.card ≤ J.card)
    (c d : ℕ) (hd : 1 ≤ d) :
    ∃ g : ℕ, g^7 < n^5 ∧ (Bounded.candidates E g).length ≤ (n^2+1)^g ∧
      let Y := Bounded.solve E P c g
      0 < Y.card ∧ (∀ J ∈ Y, valid E J P) ∧
      n^c * (Y.filter fun J =>
        let a := 1+(3*(c+7))^d*(2*d)^(2*d)
        128^d * (15^d*(a + d^d))^7 * n^(4*d+7) * H.card^(7*d) < J.card^(7*d)).card ≤ Y.card := by
  let g := Bounded.cutoff (Fintype.card (Fin n)) Fintype.card_pos
  have h : g^7 < Fintype.card (Fin n)^5 := (Bounded.cutoff_spec Fintype.card_pos).1
  have e := Bounded.candidate_bound E g
  have t := Bounded.ratio (G := E) (P := P) (H := H) opt c g d hd
    ((Bounded.cutoff_spec Fintype.card_pos).2 _)
  rw [Fintype.card_fin] at h e t
  exact ⟨g,h,e,t⟩

end Contract
#print axioms Contract.thin
#print axioms Contract.execution
#print axioms Contract.alternative

namespace Contract
open ReachabilityPreservers
variable {n : ℕ}
def shortWalk (E : Edges n) (s : Fin n) : ℕ → Fin n → Prop
  | 0, t => s = t
  | i+1, t => shortWalk E s i t ∨ ∃ u, shortWalk E s i u ∧ (u,t) ∈ E

theorem walk_agrees (E : Edges n) (s t : Fin n) (i : ℕ) :
    t ∈ Density.layer E s i ↔ shortWalk E s i t := by
  induction i generalizing t with
  | zero => simp [Density.layer,shortWalk,eq_comm]
  | succ i ih =>
    rw [Density.layer,Search.step,mem_union,shortWalk,ih]
    apply or_congr_right
    constructor
    · intro h
      obtain ⟨⟨u,v⟩,m,rfl⟩ := mem_image.mp h
      exact ⟨u,(ih _).mp (mem_filter.mp m).2,(mem_filter.mp m).1⟩
    · rintro ⟨u,h,m⟩
      exact mem_image.mpr ⟨(u,t),mem_filter.mpr ⟨m,(ih _).mpr h⟩,rfl⟩

theorem hubs [Nonempty (Fin n)] (E P H : Edges n) (pr : valid E H P)
    (far : ∀ p ∈ P, p.1 ≠ p.2 → path E p.1 p.2 →
      ¬shortWalk E p.1 (n/Search.tuning n + 1) p.2) :
    let k := Search.tuning n
    let d := n/k + 1
    let a := Density.direct E P d
    let X := Density.extract E P d
    a.count E P.card (Density.active E P) ≤ (n+1)*n^2 ∧ valid E X P ∧
      X.card ≤ 8*(2*(Nat.log 2 n+1)+1)*k*H.card := by
  have m := Density.Policy.total (Density.direct E P (n/Search.tuning n+1)) E P
  rw [Fintype.card_fin] at m
  have z := Density.long_only (G := E) (P := P) (H := H) pr (by
    intro p hp
    obtain ⟨h,t⟩ := mem_filter.mp hp
    rw [Fintype.card_fin,walk_agrees]
    exact far p (mem_filter.mp h).1 t ((Search.from_spec _ _ _).mp (mem_filter.mp h).2))
  rw [Fintype.card_fin] at z
  exact ⟨m,z⟩

theorem algo4 [Nonempty (Fin n)] (E P H : Edges n) (pr : valid E H P)
    (small : H.card^7 ≤ n^5) (a : Density.Policy (Fin n)) (F : ℕ)
    (services : a.services E P F) :
    let X := Density.solve E P a.menu
    valid E X P ∧ X.card ≤ 8*F*(2*(Nat.log 2 n+1)+1)*Search.tuning n*H.card := by
  have z := Density.Policy.reduce (G := E) (P := P) (H := H) pr
    (by rw [Fintype.card_fin]; exact small) services
  rw [Fintype.card_fin] at z
  exact z
end Contract
#print axioms Contract.hubs
#print axioms Contract.algo4

namespace Contract
open ReachabilityPreservers
open scoped Classical
variable {n : ℕ} [Nonempty (Fin n)]

theorem rounding (G Q : Edges n) (x : Rounding.LP (Fin n)) (d k c : ℕ)
    (live : Q.Nonempty) (pos : 0 < k) (bal : n*d ≤ 2*k^2)
    (den : 0 < x.scale) (total : Q.card*x.scale ≤ 2*(∑ p ∈ Q, x.value p))
    (bounds : ∀ p ∈ Q, x.value p ≤ x.scale)
    (source : ∀ p ∈ Q, ∀ v, x.pos p 0 v = if v = p.1 then x.value p else 0)
    (sink : ∀ p ∈ Q, ∀ v, x.pos p d v = if v = p.2 then x.value p else 0)
    (outgoing : ∀ p ∈ Q, ∀ i < d, ∀ v, (∑ w, x.flux p i (v,w)) = x.pos p i v)
    (incoming : ∀ p ∈ Q, ∀ i < d, ∀ w, (∑ v, x.flux p i (v,w)) = x.pos p (i+1) w)
    (arcs : ∀ p ∈ Q, ∀ i < d, ∀ v w, v ≠ w → (v,w) ∉ G → x.flux p i (v,w) = 0)
    (cap : ∀ p ∈ Q, ∀ e ∈ G, e.1 ≠ e.2 → (∑ i ∈ range d, x.flux p i e) ≤ x.cap e) :
    let Y := Rounding.law G Q x d k c
    let b := max (∑ e ∈ G, x.cap e)
      (max (Q.image Prod.fst).card (Q.image Prod.snd).card*x.scale)
    0 < Y.card ∧ n^c*(Y.filter fun J => ¬ (J ⊆ G ∧
      (∀ p ∈ Q, x.scale ≤ 4*x.value p → path J p.1 p.2) ∧
      J.card*x.scale ≤ (6*(c+3)+24)*(Nat.log 2 n+1)*k*b)).card ≤ Y.card := by
  have ok : x.Feasible G Q d := by
    refine ⟨den,total,fun p h => ⟨bounds p h,funext (source p h),funext (sink p h),?_,cap p h⟩⟩
    intro i l
    refine ⟨outgoing p h i l,incoming p h i l,fun v w m => ?_⟩
    exact or_iff_not_imp_left.mpr fun ne => by_contra fun z => m.ne' (arcs p h i l v w ne z)
  have t := Rounding.guarantee ok live pos (by rw [Fintype.card_fin]; exact bal) c
  rw [Fintype.card_fin] at t
  refine ⟨t.1,le_trans ?_ t.2⟩
  apply Nat.mul_le_mul_left
  apply Multiset.card_le_card
  apply Multiset.monotone_filter_right
  intro J bad h
  apply bad
  exact ⟨h.1,fun p m b => (Search.from_spec _ _ _).mp
    (mem_filter.mp (h.2.1 (mem_filter.mpr ⟨m,b⟩))).2,h.2.2⟩

theorem adaptiveLP (G P H : Edges n) (X : Rounding.Tables (Fin n)) (T : Rounding.Trees (Fin n))
    (c F : ℕ) (hn : 2 ≤ n) (pr : valid G H P) (small : H.card^7 < n^5)
    (s : Rounding.Optimizer G P X) (j : Rounding.Junctions G P T c F)
    (l : (6*(c+6)+24)*(Nat.log 2 n+1) ≤ F) :
    let Z := Rounding.smallLaw G P X T c
    0 < Z.card ∧ n^c*(Z.filter fun A => ¬ (valid G A P ∧
      A.card ≤ 8*F*(2*(Nat.log 2 n+1)+1)*Search.tuning n*H.card)).card ≤ Z.card := by
  have r := Rounding.small_bound (H := H) (by rw [Fintype.card_fin]; exact hn) s j pr
    (by rw [Fintype.card_fin]; exact small) (by rw [Fintype.card_fin]; exact l)
  rw [Fintype.card_fin] at r
  exact ⟨Rounding.positive j X,r⟩
end Contract
#print axioms Contract.rounding
#print axioms Contract.adaptiveLP

namespace Contract
open ReachabilityPreservers
open scoped Classical
variable {n : ℕ}

theorem fixedRoot (G P Q A : Edges n) (r : Fin n) (X : MDGC.Solutions (Fin n))
    (h : ℕ) (hn : 2 ≤ n) (hh : 0 < h) (service : MDGC.Solver G P h X)
    (ne : Q.Nonempty) (d : ∀ p ∈ Q, p ∈ P ∧ path G p.1 p.2 ∧ p.1 ≠ p.2)
    (a : A ⊆ G) :
    let M := Q.filter fun p => path A p.1 r ∧ path A r p.2
    let B := MDGC.result X h Q r
    let R := Q.filter fun p => path B p.1 p.2
    0 < M.card → B ⊆ G ∧ 0 < R.card ∧
      B.card*M.card ≤ (16*(4*(h+1))*(Nat.log 2 (2*Q.card)+1+1)) *
        (8*h*MDGC.width n h)*A.card*R.card := by
  intro M B R
  have sub : Q ⊆ Density.active G P := by
    intro p m
    obtain ⟨l,u,v⟩ := d p m
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨l,(Search.from_spec _ _ _).mpr u⟩,v⟩
  have e : M = Density.fans A Q r := by
    ext p
    simp only [M,Density.fans,mem_filter,Search.middle_eq,mem_via]
    rfl
  have f : R = Density.served Q B := by
    ext p
    simp only [R,Density.served,mem_filter,Search.from_spec]
    rfl
  rw [e,f]
  have t := MDGC.unrestricted (by rw [Fintype.card_fin];exact hn) hh service sub ne r A a
  rw [Fintype.card_fin] at t
  intro u
  exact ⟨(t u).1.1,(t u).1.2,(t u).2⟩
end Contract
#print axioms Contract.fixedRoot

namespace Contract
open ReachabilityPreservers
variable {n : ℕ}

/-- Compare costs as rational numbers, even for unequal scales. -/
theorem flowCertificate (G Q : Edges n) (d : ℕ) (x : Rounding.LP (Fin n))
    (z : Cert.Dual (Fin n)) (h : Cert.flowCheck G Q d x z = true) :
    x.Feasible G Q d ∧
    ((∑ e ∈ G, x.cap e : ℕ) : ℚ) / x.scale =
      z.reward * Q.card - ∑ p ∈ Q, z.penalty p ∧
    ∀ y : Rounding.LP (Fin n), y.Feasible G Q d →
      ((∑ e ∈ G, x.cap e : ℕ) : ℚ) / x.scale ≤ ((∑ e ∈ G, y.cap e : ℕ) : ℚ) / y.scale := by
  have opt := Cert.flow_optimal h
  have pos : 0 < (x.scale:ℚ) := Nat.cast_pos.mpr opt.1.positive
  simp only [Cert.flowCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨opt.1,(div_eq_iff pos.ne').mpr h.2,fun y m => ?_⟩
  rw [div_le_div_iff₀ pos (Nat.cast_pos.mpr m.positive)]
  change (x.cost G:ℚ)*y.scale ≤ (y.cost G:ℚ)*x.scale
  exact_mod_cast opt.2 y m

theorem treeCertificate (U t : MDGC.Tree (Fin n)) (Q : Edges n) (z : MDGC.Prices (Fin n))
    (h : MDGC.treeCheck U t Q z = true) :
    MDGC.shape t = U ∧ MDGC.nested 1 t ∧
      1 ≤ (∑ p ∈ Q, min (MDGC.load (false,p.1) 1 t) (MDGC.load (true,p.2) 1 t)) ∧
      MDGC.bill t = z.reward - z.fee Q z.initial [] U ∧
      ∀ v : MDGC.Tree (Fin n), MDGC.shape v = U → MDGC.nested 1 v →
        1 ≤ (∑ p ∈ Q, min (MDGC.load (false,p.1) 1 v) (MDGC.load (true,p.2) 1 v)) →
          MDGC.bill t ≤ MDGC.bill v := by
  have opt := MDGC.tree_optimal h
  simp only [MDGC.treeCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨opt.1.1,opt.1.2.1,opt.1.2.2,h.2.2,fun v e a b => opt.2 v ⟨e,a,b⟩⟩
end Contract
#print axioms Contract.flowCertificate
#print axioms Contract.treeCertificate

namespace Contract
open ReachabilityPreservers
variable {n : ℕ}

theorem unconditional [Nonempty (Fin n)] (G P : Edges n) (hn : 2 ≤ n) (b : ℕ) (hb : 1 ≤ b) :
    ∃ s : Cert.Submission (Fin n), Cert.audit G P (3*b) s = true ∧
    ∀ (c : ℕ) (H : Edges n), valid G H P → (∀ J, valid G J P → H.card ≤ J.card) →
    let Z := Joint.law G P c (Rounding.smallLaw G P s.flows (MDGC.family s.trees (3*b)) c)
    let k := (24*MDGC.allowance (3*b) c)^b*((8*(3*b))^(3*b)*2^(3*b) + (3*b)^(3*b))
    let a := k + (3*(c+7))^b*(2*b)^(2*b)
    0 < Z.card ∧ (∀ A ∈ Z, valid G A P) ∧
    n^c * (Z.filter fun A =>
      128^b * (15^b*(a + b^b))^7 * n^(4*b+7) * H.card^(7*b) < A.card^(7*b)).card ≤ Z.card := by
  obtain ⟨s,e,w⟩ := Cert.existence G P (by simpa only [Fintype.card_fin] using hn) hb
  refine ⟨s,e,fun c H g h => ?_⟩
  have y := w c H ⟨g,h⟩
  rw [Fintype.card_fin] at y
  exact y
end Contract
#print axioms Contract.unconditional

namespace Contract
open ReachabilityPreservers
variable {n : ℕ}

theorem computed [Nonempty (Fin n)] (G P : Edges n) (hn : 2 ≤ n) (b : ℕ) (hb : 1 ≤ b) :
    let s := Cert.build G (3*b)
    Cert.audit G P (3*b) s = true ∧
    ∀ (c : ℕ) (H : Edges n), valid G H P → (∀ J, valid G J P → H.card ≤ J.card) →
    let Z := Joint.law G P c (Rounding.smallLaw G P s.flows (MDGC.family s.trees (3*b)) c)
    let k := (24*MDGC.allowance (3*b) c)^b*((8*(3*b))^(3*b)*2^(3*b) + (3*b)^(3*b))
    let a := k + (3*(c+7))^b*(2*b)^(2*b)
    0 < Z.card ∧ (∀ A ∈ Z, valid G A P) ∧
    n^c * (Z.filter fun A =>
      128^b * (15^b*(a + b^b))^7 * n^(4*b+7) * H.card^(7*b) < A.card^(7*b)).card ≤ Z.card := by
  refine ⟨Cert.built G P _,fun c H g h => ?_⟩
  have y := Cert.produced (G := G) (P := P) (H := H)
    (by simpa only [Fintype.card_fin] using hn) hb c ⟨g,h⟩
  rw [Fintype.card_fin] at y
  exact y
end Contract
#print axioms Contract.computed

namespace Contract
open ReachabilityPreservers
variable {n : ℕ}

theorem separated [Nonempty (Fin n)] (G P : Edges n) (hn : 2 ≤ n) (b : ℕ) (hb : 1 ≤ b) :
    let s := Cert.separated G (3*b)
    Cert.audit G P (3*b) s = true ∧
    ∀ (c : ℕ) (H : Edges n), valid G H P → (∀ J, valid G J P → H.card ≤ J.card) →
    let Z := Joint.law G P c (Rounding.smallLaw G P s.flows (MDGC.family s.trees (3*b)) c)
    let k := (24*MDGC.allowance (3*b) c)^b*((8*(3*b))^(3*b)*2^(3*b) + (3*b)^(3*b))
    let a := k + (3*(c+7))^b*(2*b)^(2*b)
    0 < Z.card ∧ (∀ A ∈ Z, valid G A P) ∧
    n^c * (Z.filter fun A =>
      128^b * (15^b*(a + b^b))^7 * n^(4*b+7) * H.card^(7*b) < A.card^(7*b)).card ≤ Z.card := by
  refine ⟨Cert.verified G P _,fun c H g h => ?_⟩
  have y := Cert.separated_ratio (G := G) (P := P) (H := H)
    (by simpa only [Fintype.card_fin] using hn) hb c ⟨g,h⟩
  rw [Fintype.card_fin] at y
  exact y
end Contract
#print axioms Contract.separated

namespace Contract
open ReachabilityPreservers MDGC
variable {n : ℕ}

theorem compact (T : MDGC.Tree (Fin n)) (Q : Edges n) (x : Rates) :
    let N := MDGC.size T
    let L := Sparse.rows T Q
    L.length ≤ 2*N + Q.card*(4*N+2) + 1 ∧
    Sparse.cells L ≤ 3*(2*N+Q.card*(4*N+2)) + Q.card + 1 ∧
    ((∃ y : Sparse.Assignment (Fin n), y.gate = x ∧ Sparse.check y L = true) ↔
      let U := fill x [] T
      nested 1 U ∧ 1 ≤ ∑ p ∈ Q, min (load (false,p.1) 1 U) (load (true,p.2) 1 U)) := by
  obtain ⟨a,b,_⟩ := Sparse.counts T Q
  rw [← Nat.add_assoc] at b
  refine ⟨a,b,?_⟩
  rw [Sparse.projection]
  exact and_congr (boundsList_iff T [] (fun _ => 1) x) (list_norm T Q x)

theorem separator (T : MDGC.Tree (Fin n)) (Q : Edges n) (x : Rates) :
    let a := Sep.oracle T Q x
    a.visits = 2*Q.card*MDGC.size T ∧ a.form.length ≤ Q.card*MDGC.size T ∧
    (Sep.value x a.form < 1 ↔
      (∑ p ∈ Q, min (load (false,p.1) 1 (fill x [] T)) (load (true,p.2) 1 (fill x [] T))) < 1) ∧
    ∀ y, 1 ≤ funds (fill y [] T) Q → 1 ≤ Sep.value y a.form := by
  obtain ⟨u,l,_,v,_⟩ := Sep.spec T Q x
  exact ⟨u,l,by rw [v];rfl,fun y h => sub_nonneg.mp ((Sep.separates T Q x).2.2.2.1 y h)⟩
end Contract
#print axioms Contract.compact
#print axioms Contract.separator

namespace Contract
open ReachabilityPreservers
variable {n : ℕ}

theorem homogeneous {m B : ℕ} (A : Fin m → Fin n → ℤ) (d : Fin n)
    (h : ∀ j i, (A j i).natAbs ≤ B)
    (x : Fin n → ℚ) (pos : x d = 1) (nn : ∀ i, 0 ≤ x i)
    (eq : ∀ j, ∑ i, (A j i:ℚ)*x i = 0) :
    ∃ p : Fin n → ℕ, 0 < p d ∧ (∀ j, ∑ i, A j i*p i = 0) ∧
      ∀ i, p i ≤ (2*(n*B)+1)^m := by
  obtain ⟨p,e,k⟩ := Short.small h (Short.clear_den (A := A) (x := x) (d := d) ⟨pos,nn,eq⟩)
  exact ⟨p,e.1,e.2,by simpa only [Short.bound,Fintype.card_fin] using k⟩

open MDGC
theorem short_tree (T : MDGC.Tree (Fin n)) (Q : Edges n) (fixed : shape T = T) :
    let P := Sparse.ceiling T Q
    Fintype.card (Sparse.Column T Q) ≤ P ∧ (Sparse.rows T Q).length ≤ P ∧
    ((∃ p, Sparse.inspect T Q p = true) ↔
      1 ≤ ∑ pair ∈ Q, min (load (false,pair.1) 1 T) (load (true,pair.2) 1 T)) ∧
    ∀ p, Sparse.inspect T Q p = true →
      let U := Sparse.readTree p
      (∀ i, p i ≤ 2^ReachabilityPreservers.Short.LP.poly P) ∧
      shape U = T ∧ nested 1 U ∧ 1 ≤ funds U Q ∧
      bill U = (p (some none):ℚ)/p none ∧
      ∀ W, shape W = T → nested 1 W → 1 ≤ funds W Q → bill U ≤ bill W := by
  obtain ⟨a,b,_⟩ := Sparse.dimensions T Q
  refine ⟨a,by simpa only [Sparse.Index,Fintype.card_fin] using b,
    Sparse.exact_iff fixed,fun p h => ?_⟩
  obtain ⟨l,⟨⟨u,v,w⟩,z⟩,d,_⟩ := Sparse.certificate fixed h
  rw [Sparse.inspect,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨fun i => (h.1 i).trans (Nat.pow_le_pow_right (by decide) l),
    u,v,w,d,fun W e m k => z W ⟨e,m,k⟩⟩

theorem oracle_root (f : ReachabilityPreservers.Short.Oracle)
    (G P : Edges n) (h : ℕ) :
    Solver G P h (Sparse.service f G h) ∧
    (ReachabilityPreservers.Short.Correct f →
      ∀ (r : Fin n) (Q : Edges n), 1 ≤ funds (pattern G r h) Q →
      Sparse.passes f (pattern G r h) Q = true ∧
      Sparse.service f G h Q r = Sparse.candidate f (pattern G r h) Q) := by
  refine ⟨Sparse.solves _ _ _ _,fun g r Q u => Sparse.direct ?_ g u⟩
  rw [pattern,shape,fixed,fixed]
end Contract
#print axioms Contract.homogeneous
#print axioms Contract.short_tree
#print axioms Contract.oracle_root

namespace Contract
open ReachabilityPreservers Network
variable {n : ℕ}

theorem shared_capacity (G Q : Edges n) (d : ℕ) :
    ((∃ p, Layer.check G Q d p = true) ↔ ∃ x : Rounding.LP (Fin n), x.Feasible G Q d) ∧
    ∀ p, Layer.check G Q d p = true →
    let x := Layer.result p
    x.scale = p none ∧ (∑ e ∈ G, x.cap e) = p (some none) ∧
    Q.card*x.scale ≤ 2*(∑ q ∈ Q, x.value q) ∧
    (∀ q ∈ Q, x.value q ≤ x.scale ∧
      (∀ e ∈ G, e.1 ≠ e.2 → (∑ i ∈ range d, x.flux q i e) ≤ x.cap e)) ∧
    (∀ y : Rounding.LP (Fin n), y.Feasible G Q d →
      (∑ e ∈ G, x.cap e)*y.scale ≤ (∑ e ∈ G, y.cap e)*x.scale) := by
  refine ⟨(Layer.exact_iff _ _ _).trans Cert.can_flow.symm,fun p h => ?_⟩
  obtain ⟨_,_,a,u,v,_⟩ := Layer.certificate h
  exact ⟨v,u,a.1.half,fun q m => ⟨(a.1.flows q m).bound,(a.1.flows q m).load⟩,a.2⟩

theorem one_step (G Q : Edges n) (d : ℕ) (hd : 0 < d) (ne : Q.Nonempty)
    (cover : Q.card ≤ 2*(G ∩ Q).card)
    (diff : ∀ p ∈ Q, p.1 ≠ p.2)
    (distinct : ∀ p ∈ Q, ∀ q ∈ Q, p.1=q.1 → p=q) :
    let x := Direct.send G Q
    Cert.flowCheck G Q d x Direct.prices = true ∧
    x.Optimal G Q d ∧ 2*(∑ e ∈ G, x.cap e) = Q.card*x.scale ∧ x.scale ≤ 2*Q.card := by
  have h : Direct.good G Q d = true := by
    rw [Direct.good,decide_eq_true_eq]
    exact ⟨hd,card_pos.mpr ne,cover,fun p m => ⟨diff p m,distinct p m⟩⟩
  exact ⟨Direct.checked h,Direct.exact_cost h⟩

theorem shared_solver [Nonempty (Fin n)] (G P : Edges n) (f : Short.Oracle)
    (h c : ℕ) (u : Layer.Stream (Fin n)) :
    let a := Layer.run f G P h c u
    Rounding.Optimizer G P (Layer.tables f G) ∧
    MDGC.Solver G P h (MDGC.Sparse.service f G h) ∧
    a.1.length ≤ n^2 ∧ (a.1.map Layer.Branch.calls).sum + a.1.length*n ≤ n^2*(n+1) ∧
    (Short.Correct f → Layer.Branch.fallback ∉ a.1) := by
  exact ⟨Layer.refines _ _ _,MDGC.Sparse.solves _ _ _ _,by
    simpa only [Fintype.card_fin] using Layer.requests f G P h c u⟩
end Contract
#print axioms Contract.shared_capacity
#print axioms Contract.one_step
#print axioms Contract.shared_solver
