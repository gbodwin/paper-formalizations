import ReachabilityPreservers

/- A uniform repair of the additive term in arXiv 1710.11250v3, Lemma 3.
No LP service, optimum, threshold or real exponent is an algorithm input. -/
namespace ReachabilityPreservers.LemmaThree
open Finset
variable {V : Type*} [LinearOrder V] [Fintype V] {G H P : Graph V}

def path (G : Graph V) (p : V × V) :=
  (MDGC.arc G p.1 p.2 (Fintype.card V)).getD ∅

def base (G P : Graph V) := (Density.active G P).biUnion (path G)

theorem single (h : Preserves G H P) {p : V × V} (m : p ∈ Density.active G P) :
    path G p ⊆ G ∧ Reach (path G p) p.1 p.2 ∧ (path G p).card ≤ H.card+1 := by
  have a := Density.layer_sub h.1 _ _ (MDGC.close (Density.live_path h m))
  obtain ⟨E,e,u⟩ := MDGC.exists_arc (min_le_left _ _) a
  have t : path G p = E := by simp [path,e]
  rw [t]
  exact ⟨(MDGC.arc_spec e).1,(MDGC.arc_spec e).2.1,u.trans (min_le_right _ _)⟩

theorem baseline (h : Preserves G H P) :
    Preserves G (base G P) P ∧ (base G P).card ≤ H.card^2*(H.card+1) := by
  let Q := Density.active G P
  refine ⟨⟨biUnion_subset.mpr (fun p m => (single h m).1),?_⟩,?_⟩
  · intro p m r
    by_cases a : p.1 = p.2
    · rw [a]
    have q : p ∈ Q := mem_filter.mpr ⟨mem_filter.mpr ⟨m,(Search.from_spec _ _ _).mpr r⟩,a⟩
    exact liftReach (subset_biUnion_of_mem _ q) (single h q).2.1
  have l : Q ⊆ (Q.image Prod.fst) ×ˢ (Q.image Prod.snd) :=
    fun _ m => mem_product.mpr ⟨mem_image_of_mem _ m,mem_image_of_mem _ m⟩
  have u := Density.lower_bound h
  have z : Q.card ≤ H.card^2 := by
    apply (card_le_card l).trans
    rw [card_product,sq]
    exact Nat.mul_le_mul ((le_max_left _ _).trans u) ((le_max_right _ _).trans u)
  apply card_biUnion_le.trans
  apply (sum_le_sum (s := Q) (fun p m => (single h m).2.2)).trans
  simpa using Nat.mul_le_mul_right (H.card+1) z

theorem tiny {n k o : ℕ} (hk : 0 < k) (s : n^3 ≤ k^4*o) (e : k*o < n) :
    o^2*(o+1) ≤ 2*k*o := by
  have hp : 0 < o := by
    by_contra! b
    have z : o = 0 := by omega
    rw [z,mul_zero] at s
    have hn : 0 < n := by omega
    exact s.not_gt (by positivity)
  have a : o^2 ≤ k := by
    suffices y : k^3*o*o^2 ≤ k^3*o*k from Nat.le_of_mul_le_mul_left y (by positivity)
    calc
      _ = (k*o)^3 := by ring
      _ ≤ n^3 := Nat.pow_le_pow_left e.le _
      _ ≤ k^4*o := s
      _ = _ := by ring
  calc
    _ ≤ k*(2*o) := Nat.mul_le_mul a (by omega)
    _ = _ := by ring

def price (n c : ℕ) := Thin.factor n c+6+8*bits n

variable [Nonempty V]

def cover (G P : Graph V) (k : ℕ) :=
  let n := Fintype.card V
  Search.route G P k (2*n/k) (2*bits n)

theorem wide {k c : ℕ} (h : Preserves G H P) (hk : 0 < k)
    (s : Fintype.card V^3 ≤ k^4*H.card) (e : Fintype.card V ≤ k*H.card)
    {A : Graph V} (a : ThinOK G P A k)
    (b : A.card ≤ (Thin.levels (Fintype.card V)+1)*Thin.block (Fintype.card V) k c*H.card) :
    Preserves G (A ∪ cover G P k) P ∧
    (A ∪ cover G P k).card ≤ price (Fintype.card V) c*k*H.card := by
  let n := Fintype.card V
  have l : P.card < 2^(2*bits n) := by
    rw [mul_comm,pow_mul]
    exact (Thin.cap P).trans_lt (Nat.pow_lt_pow_left
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n) (by decide))
  have r : 2*n ≤ (2*n/k+1)*k := (Nat.lt_div_mul_add hk).le.trans (by rw [add_mul,one_mul])
  obtain ⟨j,g⟩ := Search.route_spec G P k _ _ hk r l
  refine ⟨⟨union_subset a.1 j.1,fun p m u => ?_⟩,?_⟩
  · by_cases eq : p.1 = p.2
    · rw [eq]
    rcases lt_or_ge (via G p).card k with z|z
    · exact liftReach subset_union_left (a.2 p m z u)
    exact liftReach subset_union_right (j.2 p (mem_filter.mpr ⟨m,eq,z⟩) u)
  have t := (g H h).trans (thick_cost hk (Nat.div_mul_le_self _ _) s e)
  have y := b.trans (Nat.mul_le_mul_right _ (Thin.scaling hk n c))
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add y t).trans
  unfold price n
  exact le_of_eq (by ring)


def merge (G P : Graph V) (k : ℕ) (z : Graph V × Graph V) :=
  Search.pick G P (z.1 ∪ cover G P k) z.2

def sweep (G P : Graph V) (c : ℕ) : ℕ → Multiset (Graph V)
  | 0 => {base G P}
  | i+1 => (Thin.sample G P (i+1) c ×ˢ sweep G P c i).map (merge G P (i+1))

theorem invariant (G P : Graph V) (c i : ℕ) :
    0 < (sweep G P c i).card ∧
    ∀ J ∈ sweep G P c i, Preserves G J P ∧ J.card ≤ (base G P).card := by
  have g : Preserves G G P := ⟨by rfl,fun _ _ => id⟩
  induction i with
  | zero =>
    rw [sweep]
    refine ⟨by simp,fun J m => ?_⟩
    rw [Multiset.mem_singleton.mp m]
    exact ⟨(baseline g).1,le_rfl⟩
  | succ i ih =>
    rw [sweep]
    refine ⟨?_,fun J m => ?_⟩
    · rw [Multiset.card_map,Multiset.card_product]
      exact Nat.mul_pos (Thin.lemma_two g (i+1) c).1 ih.1
    obtain ⟨⟨A,B⟩,q,rfl⟩ := Multiset.mem_map.mp m
    exact Search.pick_spec _ _ _ _ _ (.inr (ih.2 B (Multiset.mem_product.mp q).2))

theorem at_threshold (h : Preserves G H P) {k i : ℕ}
    (hk : 0 < k) (hi : k ≤ i) (s : Fintype.card V^3 ≤ k^4*H.card) (c : ℕ) :
    let n := Fintype.card V
    let Y := sweep G P c i
    n^c * Thin.overload (price n c*k*H.card) Y ≤ Y.card := by
  let n := Fintype.card V
  let t := price n c*k*H.card
  change n^c * Thin.overload t (sweep G P c i) ≤ _
  by_cases sm : k*H.card < n
  · have b : (base G P).card ≤ t := by
      apply (baseline h).2.trans
      apply (tiny hk s sm).trans
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by unfold price;omega))
    have z : Thin.overload t (sweep G P c i) = 0 := by
      apply Multiset.card_eq_zero.mpr
      exact Multiset.filter_eq_nil.mpr fun J m => (((invariant G P c i).2 J m).2.trans b).not_gt
    rw [z,mul_zero]
    exact Nat.zero_le _
  induction i with
  | zero => omega
  | succ i ih =>
    rw [sweep,Multiset.card_map,Multiset.card_product,Thin.overload,Multiset.filter_map,Multiset.card_map]
    by_cases e : k = i+1
    · rw [← e]
      obtain ⟨_,a,b⟩ := Thin.lemma_two h k c
      let u := (Thin.levels n+1)*Thin.block n k c*H.card
      have q := Joint.left (Thin.sample G P k c) (sweep G P c i)
        (fun z => t < (merge G P k z).card) (fun A => u < A.card) (by
        intro A m B _ err
        by_contra! l
        exact err.not_ge (Search.pick_spec G P (A ∪ cover G P k) B t
          (.inl (wide (c := c) h hk s (le_of_not_gt sm) (a A m) l))).2)
      apply (Nat.mul_le_mul_left _ q).trans
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ b
    · have z := Joint.right (Thin.sample G P (i+1) c) (sweep G P c i)
        (fun z => t < (merge G P (i+1) z).card) (fun B => t < B.card) (by
          intro A _ B m lt
          exact lt_of_lt_of_le lt (Search.pick_spec G P (A ∪ cover G P (i+1)) B B.card
            (.inr ⟨((invariant G P c i).2 B m).1,le_rfl⟩)).2)
      apply (Nat.mul_le_mul_left _ z).trans
      rw [mul_left_comm]
      exact Nat.mul_le_mul_left _ (ih (by omega))


theorem scale {n o : ℕ} (hn : 0 < n) (ho : 0 < o) (cap : o ≤ n^2) :
    ∃ k, 0 < k ∧ k ≤ n ∧ n^3 ≤ k^4*o ∧ k^4*o ≤ 16*n^3 := by
  let S := (range (n+1)).filter fun j => n^3 ≤ j^4*o
  have r : n ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),
    (Nat.pow_le_pow_right hn (show 3 ≤ 4 by decide)).trans (Nat.le_mul_of_pos_right _ ho)⟩
  let h : S.Nonempty := ⟨n,r⟩
  let k := S.min' h
  have m : n^3 ≤ k^4*o := (mem_filter.mp (min'_mem S h)).2
  have pos : 0 < k := by
    by_contra! b
    rw [show k=0 by omega,zero_pow (by decide : 4 ≠ 0),zero_mul] at m
    exact m.not_gt (by positivity)
  have l : k ≤ n := min'_le _ _ r
  refine ⟨k,pos,l,m,?_⟩
  by_cases e : k = 1
  · rw [e,one_pow,one_mul]
    exact cap.trans ((Nat.pow_le_pow_right hn (show 2 ≤ 3 by decide)).trans
      (Nat.le_mul_of_pos_left _ (by decide)))
  have q : (k-1)^4*o < n^3 := by
    by_contra! b
    have z : k ≤ k-1 := min'_le S _ (mem_filter.mpr ⟨mem_range.mpr (by omega),b⟩)
    omega
  calc
    _ ≤ (2*(k-1))^4*o := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    _ = 16*((k-1)^4*o) := by ring
    _ ≤ 16*n^3 := Nat.mul_le_mul_left _ q.le

/-- Full-range repair. The reference graph may be any preserver, including an optimum. -/
theorem lemma_three (h : Preserves G H P) (c : ℕ) :
    let n := Fintype.card V
    let Y := sweep G P c n
    0 < Y.card ∧ (∀ A ∈ Y, Preserves G A P) ∧
    n^c*(Y.filter fun A => 16*price n c^4*n^3*H.card^3 < A.card^4).card ≤ Y.card := by
  let n := Fintype.card V
  let Y := sweep G P c n
  obtain ⟨p,m⟩ := invariant G P c n
  refine ⟨p,fun A e => (m A e).1,?_⟩
  by_cases z : H.card = 0
  · have ok : (Y.filter fun A => 16*price n c^4*n^3*H.card^3 < A.card^4) = 0 := by
      apply Multiset.filter_eq_nil.mpr
      intro A a
      have u := (m A a).2.trans (baseline h).2
      simp [z] at u
      simp [u]
    rw [ok,Multiset.card_zero,mul_zero]
    exact Nat.zero_le _
  obtain ⟨k,hk,l,s,u⟩ := scale Fintype.card_pos (Nat.pos_of_ne_zero z) (Thin.cap H)
  apply le_trans _ (at_threshold h hk l s c)
  apply Nat.mul_le_mul_left
  apply Multiset.card_le_card
  apply Multiset.monotone_filter_right
  intro A v
  apply lt_of_not_ge
  intro b
  apply v.not_ge
  calc
    A.card^4 ≤ (price n c*k*H.card)^4 := Nat.pow_le_pow_left b _
    _ = price n c^4 * (k^4*H.card)*H.card^3 := by ring
    _ ≤ price n c^4 * (16*n^3)*H.card^3 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ u)
    _ = _ := by dsimp only [n];ring


/-- Exact specialization to alpha=a/b with a positive denominator. D is the
reciprocal lower-bound constant rounded up. This also works beyond the cited range. -/
theorem rational (h : Preserves G H P) {a b D : ℕ} (_hb : 0 < b)
    (regime : Fintype.card V^(4*b) ≤ Fintype.card V^(5*a)*(D*H.card)^(5*b)) (c : ℕ) :
    let n := Fintype.card V
    let Y := sweep G P c n
    n^c*(Y.filter fun A =>
      (16*price n c^4*D)^(5*b)*n^(11*b+5*a)*H.card^(20*b) < A.card^(20*b)).card ≤ Y.card := by
  let n := Fintype.card V
  let u := 16*price n c^4
  apply le_trans _ (lemma_three h c).2.2
  apply Nat.mul_le_mul_left
  apply Multiset.card_le_card
  apply Multiset.monotone_filter_right
  intro A e
  apply lt_of_not_ge
  intro l
  apply e.not_ge
  change A.card^(20*b) ≤ (u*D)^(5*b)*n^(11*b+5*a)*H.card^(20*b)
  calc
    _ = (A.card^4)^(5*b) := by rw [← pow_mul,← mul_assoc];rfl
    _ ≤ (u*n^3*H.card^3)^(5*b) := Nat.pow_le_pow_left l _
    _ = u^(5*b)*n^(11*b)*H.card^(15*b)*n^(4*b) := by
      simp only [mul_pow,← pow_mul]
      ring
    _ ≤ u^(5*b)*n^(11*b)*H.card^(15*b)*(n^(5*a)*(D*H.card)^(5*b)) :=
      Nat.mul_le_mul_left _ regime
    _ = _ := by rw [mul_pow,mul_pow];ring


abbrev Tape (V : Type*) := ℕ → Thin.Sampler V

def trial (G P : Graph V) (c k : ℕ) (t : Thin.Sampler V) :=
  let n := Fintype.card V
  Thin.play G P k (Thin.levels n) (Thin.block n k c) t 0
    (G.card*Thin.levels n+1) (fun _ => 0)

/-- One pass over a supplied tape. Malformed symbols cause rejection. -/
def play (G P : Graph V) (c : ℕ) (u : Tape V) : ℕ → Option (Graph V)
  | 0 => some (base G P)
  | i+1 => do
    let B ← play G P c u i
    let A ← trial G P c (i+1) (u (i+1))
    return merge G P (i+1) (A,B)

theorem agree (G P : Graph V) (c : ℕ) (u v : Tape V) (i : ℕ) (e : ∀ k ≤ i, u k = v k) :
    play G P c u i = play G P c v i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [play,play,ih (fun k h => e k (by omega)),e (i+1) le_rfl]

theorem support (G P : Graph V) (c i : ℕ) (J : Graph V) :
    J ∈ sweep G P c i ↔ ∃ u, play G P c u i = some J := by
  induction i generalizing J with
  | zero =>
    rw [sweep,Multiset.mem_singleton]
    exact ⟨fun e => ⟨fun _ _ _ _ => .inr 0,by rw [play,e]⟩,fun ⟨_,a⟩ => (Option.some.inj a).symm⟩
  | succ i ih =>
    rw [sweep,Multiset.mem_map]
    constructor
    · rintro ⟨⟨A,B⟩,m,rfl⟩
      obtain ⟨a,b⟩ := Multiset.mem_product.mp m
      obtain ⟨u,r⟩ := (ih B).mp b
      obtain ⟨v,q⟩ := (Thin.play_iff G P (i+1) c A).mp a
      let w : Tape V := fun k => if k=i+1 then v else u k
      have e : play G P c w i = some B :=
        (agree _ _ _ w u i (fun k h => ite_eq_right (by omega))).trans r
      have z : trial G P c (i+1) (w (i+1)) = some A := by
        change trial G P c (i+1) v = some A at q
        simpa [w] using q
      exact ⟨w,by rw [play,e,z];rfl⟩
    · rintro ⟨u,r⟩
      rw [play] at r
      cases h : play G P c u i with
      | none => simp [h] at r
      | some B =>
        cases e : trial G P c (i+1) (u (i+1)) with
        | none => simp [h,e] at r
        | some A =>
          refine ⟨(A,B),Multiset.mem_product.mpr ⟨(Thin.play_iff _ _ _ _ _).mpr ⟨_,e⟩,
            (ih B).mpr ⟨_,h⟩⟩,?_⟩
          simpa [h,e] using r

/-- Reserve the maximum stage size for every possible round in each trial.
Smaller stages ignore unused tickets. -/
def slots (n m c : ℕ) :=
  ∑ k ∈ range n, (m*Thin.levels n+1)^2 * Thin.block n (k+1) c

omit [LinearOrder V] in
theorem budget (G : Graph V) (c : ℕ) :
    let n := Fintype.card V
    slots n G.card c ≤ 9*(c+7)*n^8 ∧
    (G.card*Thin.levels n+1)*2^Thin.levels n ≤ 12*n^5 := by
  let n := Fintype.card V
  have hn : 0 < n := Fintype.card_pos
  obtain ⟨log,s⟩ := Thin.cap_log hn
  have w : G.card*Thin.levels n+1 ≤ 3*n^3 := by
    have t := Nat.mul_le_mul (Thin.cap G) (Nat.mul_le_mul_left 2 log)
    change G.card*(2*bits n)+1 ≤ _
    have v : 1 ≤ n^3 := Nat.pow_pos hn
    nlinarith
  refine ⟨?_,(Nat.mul_le_mul w s).trans (by dsimp only [n];apply le_of_eq;ring)⟩
  apply (sum_le_sum (s := range n) (g := fun _ => (3*n^3)^2*((c+7)*n)) ?_).trans
  · rw [sum_const,card_range]
    change n*((3*n^3)^2*((c+7)*n)) ≤ 9*(c+7)*n^8;apply le_of_eq;ring
  intro k m
  apply Nat.mul_le_mul (Nat.pow_le_pow_left w _)
  apply (Nat.add_le_add (show k+1 ≤ n from mem_range.mp m) (Nat.mul_le_mul_left (c+6) log)).trans
  exact le_of_eq (by ring)


omit [Nonempty V] in
theorem trial_agree (G P : Graph V) (k b r F : ℕ) (u v : Thin.Sampler V)
    (e : ∀ j < F, ∀ w i, i < F*r → u j w i = v j w i)
    (j f : ℕ) (w : Thin.Level V) (m : j+f ≤ F) :
    Thin.play G P k b r u j f w = Thin.play G P k b r v j f w := by
  induction f generalizing j w with
  | zero => rfl
  | succ f ih =>
    have a : (fun l : Fin ((j+1)*r) => u j w l.val) =
        (fun l : Fin ((j+1)*r) => v j w l.val) :=
      funext fun l => e j (by omega) w _ (l.isLt.trans_le (Nat.mul_le_mul_right _ (by omega)))
    rw [Thin.play,Thin.play]
    have d (l : Fin ((j+1)*r)) : u j w l.val = v j w l.val := congrFun a l
    simp only [d,ih (j+1) _ (by omega)]

theorem reserved (G P : Graph V) (c : ℕ) (u v : Tape V)
    (e : let n := Fintype.card V
         let F := G.card*Thin.levels n+1
         ∀ k, 1 ≤ k → k ≤ n → ∀ j < F, ∀ w i, i < F * Thin.block n k c →
           u k j w i = v k j w i) :
    play G P c u (Fintype.card V) = play G P c v (Fintype.card V) := by
  let n := Fintype.card V
  suffices q : ∀ l ≤ n, play G P c u l = play G P c v l from q n le_rfl
  intro l
  induction l with
  | zero => exact fun _ => rfl
  | succ l ih =>
    intro m
    have a : trial G P c (l+1) (u (l+1)) = trial G P c (l+1) (v (l+1)) :=
      trial_agree G P _ _ _ _ _ _ (e _ (by omega) m) _ _ _ (by omega)
    rw [play,play,ih (by omega),a]

end ReachabilityPreservers.LemmaThree

namespace CheckThree
open ReachabilityPreservers LemmaThree
abbrev Edges (n : ℕ) := Finset (Fin n × Fin n)
variable {n : ℕ}
def valid (G P A : Edges n) :=
  let path := fun E : Edges n => Relation.ReflTransGen (fun u v => (u,v) ∈ E)
  A ⊆ G ∧ ∀ p ∈ P, path G p.1 p.2 → path A p.1 p.2

open scoped Classical in
theorem full [Nonempty (Fin n)] (G P : Edges n) (c : ℕ) :
    let Y := sweep G P c n
    let l := Nat.log 2 n + 1
    let F := 3*(c+7)*l^2+6+8*l
    0 < Y.card ∧ (∀ A ∈ Y, valid G P A) ∧
      n^c*(Y.filter fun A => ∃ H, valid G P H ∧
        16*F^4*n^3*H.card^3 < A.card^4).card ≤ Y.card := by
  obtain ⟨H,a,b⟩ := opt_exists G P
  have z := lemma_three a c
  rw [Fintype.card_fin] at z
  refine ⟨z.1,z.2.1,?_⟩
  apply le_trans _ z.2.2
  apply Nat.mul_le_mul_left
  apply Multiset.card_le_card
  apply Multiset.monotone_filter_right
  rintro A ⟨J,h,m⟩
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (b J h) _)) m

end CheckThree
open ReachabilityPreservers.LemmaThree
#print axioms CheckThree.full
#print axioms rational
#print axioms support
#print axioms reserved
#print axioms budget
