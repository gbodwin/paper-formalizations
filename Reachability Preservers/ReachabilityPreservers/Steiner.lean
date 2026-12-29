import ReachabilityPreservers.Hitting

namespace ReachabilityPreservers
open Finset

section Cover
variable {V ι : Type*} [Fintype V] [DecidableEq V]
theorem cover (T : ι → Finset V) (k r L : ℕ) (hk : 0 < k)
    (hr : 2 * Fintype.card V ≤ (r+1) * k)
    (P : Finset ι) (small : P.card < 2^L) (fat : ∀ i ∈ P, k ≤ (T i).card) :
    ∃ R : Finset V, R.card ≤ r * L ∧ ∀ i ∈ P, ∃ v ∈ R, v ∈ T i := by
  classical
  induction L generalizing P with
  | zero =>
    simp only [pow_zero] at small
    have eq : P = ∅ := card_eq_zero.mp (by omega)
    exact ⟨∅,by simp,by simp [eq]⟩
  | succ L ih =>
    obtain ⟨R,hR,b⟩ := hitting T P r
    let Q := leftOver T P R
    have f : ∀ i ∈ Q, k ≤ (T i).card := fun i hi => fat i (mem_filter.mp hi).1
    have t : Q.card * k ≤ ∑ i ∈ Q, (T i).card := by
      simpa using sum_le_sum (s := Q) f
    have q : Q.card < 2^L := by
      by_cases hv : Fintype.card V = 0
      · have e : Q = ∅ := eq_empty_of_forall_notMem fun i hi =>
          (show k ≤ 0 from (f i hi).trans ((card_le_univ _).trans hv.le)).not_gt hk
        simp [e]
      have a : Fintype.card V * (Q.card * 2) ≤ Fintype.card V * P.card := by
        calc
          _ = Q.card * (2 * Fintype.card V) := by ring
          _ ≤ Q.card * ((r+1)*k) := Nat.mul_le_mul_left _ hr
          _ = (r+1) * (Q.card * k) := by ring
          _ ≤ _ := (Nat.mul_le_mul_left _ t).trans b
      rw [pow_succ] at small
      have := Nat.le_of_mul_le_mul_left a (Nat.pos_of_ne_zero hv)
      omega
    obtain ⟨U,hu,w⟩ := ih Q q f
    refine ⟨U ∪ R,(card_union_le _ _).trans (by rw [mul_add,mul_one]; omega),fun i hi => ?_⟩
    by_cases h : i ∈ Q
    · obtain ⟨v,a,b⟩ := w i h
      exact ⟨v,mem_union_left _ a,b⟩
    by_contra hn
    exact h (mem_filter.mpr ⟨hi,fun v hv u => hn ⟨v,mem_union_right _ hv,u⟩⟩)

end Cover

variable {V : Type*} [DecidableEq V] [Fintype V]
variable {G H P : Graph V}

def SteinerOptimal (G P H : Graph V) : Prop :=
  Preserves G H P ∧ ∀ J, Preserves G J P → H.card ≤ J.card

omit [DecidableEq V] [Fintype V] in
theorem opt_exists (G P : Graph V) : ∃ H, SteinerOptimal G P H := by
  classical
  let A := G.powerset.filter (fun H => Preserves G H P)
  have hg : G ∈ A := mem_filter.mpr ⟨mem_powerset.mpr (by rfl), by exact ⟨by rfl, fun _ _ => id⟩⟩
  obtain ⟨H,hH,hm⟩ := exists_min_image A card ⟨_,hg⟩
  exact ⟨H,(mem_filter.mp hH).2,fun J h => hm J (mem_filter.mpr ⟨mem_powerset.mpr h.1,h⟩)⟩

open scoped Classical in
noncomputable def thick (G P : Graph V) (k : ℕ) :=
  P.filter (fun p => p.1 ≠ p.2 ∧ k ≤ (via G p).card)

omit [DecidableEq V] in
theorem through (p : V × V) (hk : 0 < (via G p).card) : Reach G p.1 p.2 := by
  obtain ⟨v,h⟩ := card_pos.mp hk
  obtain ⟨a,b⟩ := mem_via.mp h
  exact a.trans b

omit [Fintype V] in
theorem terminals (h : Preserves G H P) (Q : Graph V)
    (hq : Q ⊆ P) (live : ∀ p ∈ Q, p.1 ≠ p.2 ∧ Reach G p.1 p.2) :
    (Q.image Prod.fst).card ≤ H.card ∧ (Q.image Prod.snd).card ≤ H.card := by
  constructor
  · apply le_trans _ (card_image_le (s := H) (f := Prod.fst))
    apply card_le_card
    intro v hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    rcases (h.2 p (hq hp) (live p hp).2).cases_head with e|⟨x,r,_⟩
    · exact ((live p hp).1 e).elim
    · exact mem_image.mpr ⟨_,r,rfl⟩
  · apply le_trans _ (card_image_le (s := H) (f := Prod.snd))
    apply card_le_card
    intro v hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    rcases (h.2 p (hq hp) (live p hp).2).cases_tail with e|⟨x,_,r⟩
    · exact ((live p hp).1 e.symm).elim
    · exact mem_image.mpr ⟨_,r,rfl⟩

theorem thick_cover (G P : Graph V) (k r L : ℕ) (hk : 0 < k)
    (hr : 2 * Fintype.card V ≤ (r+1) * k) (small : P.card < 2^L) :
    ∃ J, Preserves G J (thick G P k) ∧ ∀ H, Preserves G H P →
      J.card ≤ 2 * (3 * Fintype.card V + Nat.sqrt (Fintype.card V * (r*L * H.card * (r*L)))) := by
  let Q := thick G P k
  have sub : Q ⊆ P := filter_subset _ _
  have fat (p) (hp : p ∈ Q) : k ≤ (via G p).card := (mem_filter.mp hp).2.2
  obtain ⟨R,b,w⟩ := cover (via G) k r L hk hr Q (lt_of_le_of_lt (card_le_card sub) small) fat
  let A := R ×ˢ Q.image Prod.fst
  let B := R ×ˢ Q.image Prod.snd
  obtain ⟨X,x,bx⟩ := theorem_one (rev G) A R fun _ h => (mem_product.mp h).1
  obtain ⟨Y,y,by'⟩ := theorem_one G B R fun _ h => (mem_product.mp h).1
  refine ⟨rev X ∪ Y,⟨union_subset (rev_sub x.1) y.1,fun p hp _ => ?_⟩,fun H h => ?_⟩
  · obtain ⟨v,hv,t⟩ := w p hp
    obtain ⟨l,u⟩ := mem_via.mp t
    have a := x.2 (v,p.1) (mem_product.mpr ⟨hv,mem_image.mpr ⟨p,hp,rfl⟩⟩) (flipReach l)
    have d := y.2 (v,p.2) (mem_product.mpr ⟨hv,mem_image.mpr ⟨p,hp,rfl⟩⟩) u
    exact (liftReach subset_union_left (flipReach a)).trans (liftReach subset_union_right d)
  · have z := terminals h Q sub (fun p hp => ⟨(mem_filter.mp hp).2.1,through _ (hk.trans_le (fat p hp))⟩)
    have aux (T : Finset V) (ht : T.card ≤ H.card) :
        Nat.sqrt (Fintype.card V * ((R ×ˢ T).card * R.card)) ≤
        Nat.sqrt (Fintype.card V * (r*L * H.card * (r*L))) := by
      rw [card_product]
      exact Nat.sqrt_le_sqrt (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul b ht) b))
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add
      (card_image_le.trans (bx.trans (Nat.add_le_add_left (aux _ z.1) _)))
      (by'.trans (Nat.add_le_add_left (aux _ z.2) _)))

omit [DecidableEq V] [Fintype V] in
theorem thick_cost {n k r L o : ℕ} (hk : 0 < k) (hr : r*k ≤ 2*n)
    (h : n^3 ≤ k^4 * o) (hn : n ≤ k*o) :
    2 * (3*n + Nat.sqrt (n * (r*L * o * (r*L)))) ≤ (6 + 4*L)*k*o := by
  have t : n * (r*L * o * (r*L)) * k^2 ≤ (2*L*k*o)^2 * k^2 := by
    calc
      _ = n * (r*k)^2 * (L^2 * o) := by ring
      _ ≤ n * (2*n)^2 * (L^2 * o) := by gcongr
      _ = n^3 * (4 * L^2 * o) := by ring
      _ ≤ k^4 * o * (4 * L^2 * o) := Nat.mul_le_mul_right _ h
      _ = _ := by ring
  have s := Nat.le_of_mul_le_mul_right t (by positivity)
  have z := (Nat.sqrt_le _).trans s
  have u : Nat.sqrt (n * (r*L * o * (r*L))) ≤ 2*L*k*o := by
    by_contra! lt
    rw [← sq] at z
    exact z.not_gt (Nat.pow_lt_pow_left lt (by decide))
  nlinarith

omit [DecidableEq V] [Fintype V] in
theorem balance {n k o : ℕ} (hn : 0 < n) (hk : n^4 ≤ k^7) (ho : n^5 ≤ o^7) :
    n^3 ≤ k^4 * o ∧ n ≤ k*o := by
  have aux (a b : ℕ) (h : a^7 ≤ b^7) : a ≤ b := by
    by_contra! h'
    exact h.not_gt (Nat.pow_lt_pow_left h' (by decide))
  constructor
  · apply aux
    calc
      _ = (n^4)^4 * n^5 := by ring
      _ ≤ (k^7)^4 * o^7 := by gcongr
      _ = _ := by ring
  · apply aux
    calc
      _ ≤ n^9 := Nat.pow_le_pow_right hn (by decide)
      _ = n^4 * n^5 := by ring
      _ ≤ k^7 * o^7 := Nat.mul_le_mul hk ho
      _ = _ := by ring

def ThinOK (G P A : Graph V) (k : ℕ) : Prop :=
  A ⊆ G ∧ ∀ p ∈ P, (via G p).card < k → Reach G p.1 p.2 → Reach A p.1 p.2

theorem large_solution (G P : Graph V) (k L : ℕ) (hk : 0 < k) (small : P.card < 2^L) :
    ∃ J, Preserves G J (thick G P k) ∧
      ∀ A, ThinOK G P A k → Preserves G (A ∪ J) P ∧
      ∀ H, Preserves G H P → Fintype.card V ^ 3 ≤ k^4 * H.card →
        Fintype.card V ≤ k * H.card → ∀ C : ℕ, A.card ≤ C*k*H.card →
        (A ∪ J).card ≤ (C+6+4*L)*k*H.card := by
  let r := 2 * Fintype.card V / k
  have hr : 2 * Fintype.card V ≤ (r+1)*k := (Nat.lt_div_mul_add hk).le.trans (by rw [add_mul,one_mul])
  obtain ⟨J,h,b⟩ := thick_cover G P k r L hk hr small
  refine ⟨J,h,fun A ha => ⟨⟨union_subset ha.1 h.1,fun p hp u => ?_⟩,fun H hm t n C c => ?_⟩⟩
  · by_cases eq : p.1 = p.2
    · rw [eq]
    rcases lt_or_ge (via G p).card k with l|l
    · exact liftReach subset_union_left (ha.2 p hp l u)
    · exact liftReach subset_union_right (h.2 p (mem_filter.mpr ⟨hp,eq,l⟩) u)
  · have m := (b H hm).trans (thick_cost hk (Nat.div_mul_le_self _ _) t n)
    exact (card_union_le _ _).trans ((Nat.add_le_add c m).trans (by apply le_of_eq; ring))

open scoped Classical in
noncomputable def better (G P A B : Graph V) :=
  if Preserves G A P ∧ A.card ≤ B.card then A else B

theorem theorem_eleven_finite (G P : Graph V) (k L : ℕ) (hk : 0 < k)
    (hn : 0 < Fintype.card V) (scale : Fintype.card V ^ 4 ≤ k^7) (small : P.card < 2^L) :
    ∃ J, Preserves G J (thick G P k) ∧
      ∀ H A B C, SteinerOptimal G P H → ThinOK G P A k → A.card ≤ C*k*H.card →
      (H.card^7 < Fintype.card V ^ 5 → Preserves G B P ∧ B.card ≤ C*k*H.card) →
      Preserves G (better G P B (A ∪ J)) P ∧
      (better G P B (A ∪ J)).card ≤ (C+6+4*L)*k*H.card := by
  obtain ⟨J,h,b⟩ := large_solution G P k L hk small
  refine ⟨J,h,fun H A B C opt a c d => ?_⟩
  obtain ⟨p,u⟩ := b A a
  have z : (A ∪ J).card ≤ (C+6+4*L)*k*H.card ∨
      Preserves G B P ∧ B.card ≤ (C+6+4*L)*k*H.card := by
    rcases lt_or_ge (H.card^7) (Fintype.card V ^ 5) with lt|ge
    · exact .inr ⟨(d lt).1,(d lt).2.trans (by gcongr; omega)⟩
    obtain ⟨t,n⟩ := balance hn scale ge
    exact .inl (u H opt.1 t n C c)
  unfold better
  split <;> grind

end ReachabilityPreservers
