import ReachabilityPreservers.NetworkForms
namespace ReachabilityPreservers.Network
open Finset Rounding
variable {V : Type*} [LinearOrder V] [Fintype V] {G Q : Graph V} {d : ℕ} {x : Table V}

def numerators (y : LP V) : Table V
  | .cap e => y.cap e
  | .val p => y.value p
  | .arc p i e => y.flux p i e

theorem cast_flow {y : LP V} {p : Edge V} (h : Commodity G d y p) {i} (l : i < d)
    (e : Edge V) : flow G (numerators y) p i e = y.flux p i e := by
  unfold flow
  split
  · rfl
  next m =>
    have z : y.flux p i e = 0 :=
      Nat.eq_zero_of_not_pos (fun b => m ((h.move i l).arcs e.1 e.2 b))
    rw [z,Nat.cast_zero]

theorem lift {y : LP V} (h : y.Feasible G Q d) (e : y.scale = 1) :
    Valid G Q d (numerators y) := by
  constructor
  · intro v _
    cases v <;> exact Nat.cast_nonneg _
  · apply sub_nonneg.mpr
    change (Q.card:ℚ) ≤ 2*∑ p ∈ Q, (y.value p:ℚ)
    have w := h.half
    rw [e,mul_one] at w
    exact_mod_cast w
  · intro p m
    have k := (h.flows p m).bound.trans e.le
    exact sub_nonneg.mpr (by change (y.value p:ℚ) ≤ 1; exact_mod_cast k)
  · rintro ⟨p,f⟩ m
    obtain ⟨m,u⟩ := mem_product.mp m
    obtain ⟨w,n⟩ := mem_filter.mp u
    apply sub_nonneg.mpr
    have k := h.flows p m
    calc
      _ = ∑ i ∈ range d, (y.flux p i f:ℚ) := sum_congr rfl (fun _ g => cast_flow k (mem_range.mp g) f)
      _ ≤ _ := by rw [← Nat.cast_sum];exact Nat.cast_le.mpr (k.load f w n)
  rintro ⟨p,i,u⟩ m
  obtain ⟨mp,mu⟩ := mem_product.mp m
  have l : i ≤ d := Nat.le_of_lt_succ (mem_range.mp (mem_product.mp mu).1)
  have a := h.flows p mp
  apply sub_eq_zero.mpr
  change incoming G (numerators y) p i u = outgoing G d (numerators y) p i u
  trans (y.pos p i u:ℚ)
  · unfold incoming
    cases i with
    | zero => simp [a.start,point,numerators]
    | succ i =>
      simp only [Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
      rw [← (a.move i l).receive,Nat.cast_sum]
      exact sum_congr rfl (fun _ _ => cast_flow a l _)
  unfold outgoing
  split
  next g => rw [g,a.finish];simp [point,numerators]
  next g =>
    have b : i < d := lt_of_le_of_ne l g
    rw [← (a.move i b).send,Nat.cast_sum]
    exact sum_congr rfl (fun _ _ => (cast_flow a b _).symm)

theorem clear_den {I : Type*} (T : Finset I) (v : I → ℚ) (pos : ∀ i ∈ T, 0 ≤ v i) :
    ∃ M : ℕ, 0 < M ∧ ∃ w : I → ℕ, ∀ i ∈ T, (w i:ℚ) = M*v i := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1,by decide,fun _ => 0,by simp⟩
  | @insert i T _ ih =>
    obtain ⟨M,p,w,h⟩ := ih (fun _ m => pos _ (mem_insert_of_mem m))
    have z : 0 ≤ (v i).num := Rat.num_nonneg.mpr (pos _ (mem_insert_self _ _))
    refine ⟨M*(v i).den,Nat.mul_pos p (v i).den_pos,
      fun j => if j=i then M*(v i).num.toNat else w j*(v i).den,?_⟩
    intro j m
    by_cases e : j=i
    · subst j
      have a : ((v i).num.toNat:ℚ) = (v i).num := by exact_mod_cast Int.toNat_of_nonneg z
      have b := (div_eq_iff (Nat.cast_ne_zero (R := ℚ) |>.mpr (v i).den_ne_zero)).mp (v i).num_div_den
      simp only [↓reduceIte,Nat.cast_mul,a,b]
      ring
    simp only [e,↓reduceIte,Nat.cast_mul,h j ((mem_insert.mp m).resolve_left e)]
    ring

def construct (G : Graph V) (M : ℕ) (w : Var V → ℕ) : LP V :=
  let f := fun p i (e : Edge V) => if e.1=e.2 ∨ e ∈ G then w (.arc p i e) else 0
  ⟨M,fun e => w (.cap e),fun p => w (.val p),
    fun p i u => if i=0 then point p.1 (w (.val p)) u else ∑ v, f p (i-1) (v,u),f⟩

theorem lower (h : Valid G Q d x) :
    ∃ y : LP V, y.Feasible G Q d ∧ (y.cost G:ℚ) = y.scale*objective G x := by
  obtain ⟨M,p,w,k⟩ := clear_den _ _ h.pos
  let y := construct G M w
  have cap (e) (m : e ∈ G) : (y.cap e:ℚ) = M*x (.cap e) := k _ (cap_mem Q d m)
  have val (q) (m : q ∈ Q) : (y.value q:ℚ) = M*x (.val q) := k _ (val_mem G d m)
  have f (q) (m : q ∈ Q) (i) (l : i < d) (e) :
      (y.flux q i e:ℚ) = M*flow G x q i e := by
    by_cases b : e.1 = e.2 ∨ e ∈ G
    · simp only [y,construct,flow,b,↓reduceIte,k _ (arc_mem G m l e)]
    simp [y,construct,flow,b]
  have pos (q) (m : q ∈ Q) (i) (l : i ≤ d) (u) : (y.pos q i u:ℚ) = M*outgoing G d x q i u := by
    have eq := sub_eq_zero.mp (h.eq (q,i,u) (mem_product.mpr
      ⟨m,mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le l),mem_univ _⟩⟩))
    change incoming G x q i u = outgoing G d x q i u at eq
    rw [← eq]
    cases i with
    | zero =>
      change ((point q.1 (y.value q) u:ℕ):ℚ) = _
      simp [point,incoming,mul_ite,val q m]
    | succ i =>
      change ((∑ v, y.flux q i (v,u) : ℕ):ℚ) = _
      simp only [incoming,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,Nat.cast_sum,mul_sum]
      exact sum_congr rfl fun _ _ => f q m i l _
  refine ⟨y,⟨p,?_,?_⟩,?_⟩
  · have g := mul_le_mul_of_nonneg_left (sub_nonneg.mp h.target) (Nat.cast_nonneg (α := ℚ) M)
    have e : (Q.card:ℚ)*M ≤ 2*∑ q ∈ Q, (y.value q:ℚ) := by
      rw [sum_congr rfl val,← mul_sum]
      linarith
    change Q.card*M ≤ 2*∑ q ∈ Q, y.value q
    exact_mod_cast e
  · intro q m
    refine ⟨?_,rfl,?_,?_,?_⟩
    · have b : (y.value q:ℚ) ≤ M := (val q m).le.trans
        (mul_le_of_le_one_right (Nat.cast_nonneg _) (sub_nonneg.mp (h.unit q m)))
      exact Nat.cast_le.mp b
    · funext u
      apply Nat.cast_injective (R := ℚ)
      rw [pos q m d le_rfl]
      simp [outgoing,point,mul_ite,val q m]
    · intro i l
      refine ⟨?_,fun _ => rfl,?_⟩
      · intro u
        apply Nat.cast_injective (R := ℚ)
        rw [pos q m i l.le,Nat.cast_sum]
        simp only [outgoing,l.ne,↓reduceIte,mul_sum]
        exact sum_congr rfl fun _ _ => f q m i l _
      intro u v z
      by_contra b
      simp [y,construct,b] at z
    intro e m' ne
    apply Nat.cast_le (α := ℚ) |>.mp
    rw [cap e m',Nat.cast_sum,sum_congr rfl (fun i hi => f q m i (mem_range.mp hi) e),← mul_sum]
    exact mul_le_mul_of_nonneg_left (sub_nonneg.mp (h.paid (q,e)
      (mem_product.mpr ⟨m,mem_filter.mpr ⟨m',ne⟩⟩))) (Nat.cast_nonneg _)
  rw [objective,LP.cost,Nat.cast_sum,mul_sum]
  exact sum_congr rfl cap
end ReachabilityPreservers.Network
