import ReachabilityPreservers.Charges
namespace ReachabilityPreservers.Network
open Finset Run Cert Rounding
variable {V : Type*} [LinearOrder V] [Fintype V] {G Q : Graph V} {d : ℕ} {x : Table V}

def clear {I : Type*} [DecidableEq I] (v : I → ℚ) : List I → ℕ × (I → ℕ)
  | [] => (1,fun _ => 0)
  | i::t =>
    let w := clear v t
    (w.1*(v i).den,fun j => if j=i then w.1*(v i).num.toNat else w.2 j*(v i).den)

theorem cleared {I : Type*} [DecidableEq I] (v : I → ℚ) (T : List I)
    (pos : ∀ i ∈ T, 0 ≤ v i) :
    0 < (clear v T).1 ∧ ∀ i ∈ T, ((clear v T).2 i:ℚ) = (clear v T).1*v i := by
  induction T with
  | nil => simp [clear]
  | cons i T ih =>
    obtain ⟨p,h⟩ := ih (fun _ m => pos _ (List.mem_cons_of_mem _ m))
    rw [clear]
    refine ⟨Nat.mul_pos p (v i).den_pos,fun j m => ?_⟩
    by_cases e : j=i
    · subst j
      have z : 0 ≤ (v i).num := Rat.num_nonneg.mpr (pos _ List.mem_cons_self)
      have a : ((v i).num.toNat:ℚ) = (v i).num := by exact_mod_cast Int.toNat_of_nonneg z
      have b := (div_eq_iff (Nat.cast_ne_zero (R := ℚ) |>.mpr (v i).den_ne_zero)).mp (v i).num_div_den
      simp only [↓reduceIte,Nat.cast_mul,a,b]
      ring
    simp only [e,↓reduceIte,Nat.cast_mul,h j ((List.mem_cons.mp m).resolve_left e)]
    ring

def convertTable (G Q : Graph V) (d : ℕ) (x : Table V) :=
  let w := clear x (keys G Q d)
  construct G w.1 w.2

theorem converted (h : Valid G Q d x) :
    let y := convertTable G Q d x
    y.Feasible G Q d ∧ (y.cost G:ℚ) = y.scale*objective G x := by
  have hx := h.pos
  rw [← keyset] at hx
  obtain ⟨p,a⟩ := cleared x _ (fun _ m => hx _ (List.mem_toFinset.mpr m))
  let M := (clear x (keys G Q d)).1
  let w := (clear x (keys G Q d)).2
  have k : ∀ i ∈ vars G Q d, (w i:ℚ) = M*x i := by
    rw [← keyset]
    exact fun _ m => a _ (List.mem_toFinset.mp m)
  let y := construct G M w
  change y.Feasible G Q d ∧ (y.cost G:ℚ) = M*objective G x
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
  refine ⟨⟨p,?_,?_⟩,?_⟩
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

def produce (G Q : Graph V) (d : ℕ) : LP V × Dual V :=
  let s := (program G Q d).solve
  (convertTable G Q d s.x,price G s.z)

theorem passes (G Q : Graph V) (d : ℕ) :
    flowAccept G Q d (produce G Q d).1 (produce G Q d).2 = true := by
  rw [flowAccept,Bool.or_eq_true,decide_eq_true_eq]
  rcases lt_or_ge (2*(Density.closePairs G Q d).card) Q.card with b|b
  · exact Or.inl b
  right
  obtain ⟨y,e,u,_⟩ := Rounding.integral (Subset.refl G) b
  let P := program G Q d
  have p : P.Ready := ready ⟨_,lift e u⟩
  obtain ⟨f,w,_,l⟩ := Problem.solved p
  have h := feasible_iff.mp f
  let z := price G P.solve.z
  have hz : Weights G z := weights w
  have a : ∀ y, FM.Sat (domain G Q d) y → objective G P.solve.x +
      (-z.amount Q + ∑ p ∈ Q, account G d z y p) ≤ objective G y := by
    intro t m
    have v := charges (G := G) (Q := Q) (d := d) w t
    rw [← v]
    exact l t (domain_ok.mpr m)
  obtain ⟨j,g⟩ := separate hz a
  obtain ⟨m,r⟩ := converted h
  let v := convertTable G Q d P.solve.x
  change flowCheck G Q d v z = true
  simp only [flowCheck,Bool.and_eq_true,primal_iff,decide_eq_true_eq]
  refine ⟨⟨m,j⟩,le_antisymm ?_ (Cert.lower m j)⟩
  rw [r,mul_comm]
  exact mul_le_mul_of_nonneg_right g (Nat.cast_nonneg _)
end ReachabilityPreservers.Network
