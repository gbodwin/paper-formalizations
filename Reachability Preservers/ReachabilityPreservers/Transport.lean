import ReachabilityPreservers.Policy

namespace ReachabilityPreservers.Rounding
open Finset Density
variable {V : Type*} [LinearOrder V] [Fintype V] {G Q : Graph V} {p : V × V} {d : ℕ}

def point {α : Type*} [DecidableEq α] (v : α) (z : ℕ) : α → ℕ := fun w => if w = v then z else 0

/-- Integer numerators for a nonnegative layered flow with a shared denominator.
Only indices 0..d for positions and 0..d-1 for transitions are read. -/
structure LP (V : Type*) where
  scale : ℕ
  cap : V × V → ℕ
  value : V × V → ℕ
  pos : V × V → ℕ → V → ℕ
  flux : V × V → ℕ → V × V → ℕ

def LP.cost (x : LP V) (G : Graph V) := ∑ e ∈ G, x.cap e

def LP.heavy (x : LP V) (Q : Graph V) := Q.filter fun p => x.scale ≤ 4*x.value p

structure Transit (G : Graph V) (a b : V → ℕ) (f : V × V → ℕ) : Prop where
  send : ∀ u, (∑ v : V, f (u,v)) = a u
  receive : ∀ v, (∑ u : V, f (u,v)) = b v
  arcs : ∀ u v, 0 < f (u,v) → u = v ∨ (u,v) ∈ G

structure Commodity (G : Graph V) (d : ℕ) (x : LP V) (p : V × V) : Prop where
  bound : x.value p ≤ x.scale
  start : x.pos p 0 = point p.1 (x.value p)
  finish : x.pos p d = point p.2 (x.value p)
  move : ∀ i < d, Transit G (x.pos p i) (x.pos p (i+1)) (x.flux p i)
  load : ∀ e ∈ G, e.1 ≠ e.2 → (∑ i ∈ range d, x.flux p i e) ≤ x.cap e

structure LP.Feasible (x : LP V) (G Q : Graph V) (d : ℕ) : Prop where
  positive : 0 < x.scale
  half : Q.card*x.scale ≤ 2*(∑ p ∈ Q, x.value p)
  flows : ∀ p ∈ Q, Commodity G d x p

def LP.Optimal (x : LP V) (G Q : Graph V) (d : ℕ) :=
  x.Feasible G Q d ∧ ∀ y : LP V, y.Feasible G Q d → x.cost G*y.scale ≤ y.cost G*x.scale

variable {x : LP V}

theorem selected (h : x.Feasible G Q d) : Q.card ≤ 4*(x.heavy Q).card := by
  have b : 4*(∑ p ∈ Q, x.value p) ≤ Q.card*x.scale + 3*(x.heavy Q).card*x.scale := by
    rw [LP.heavy,card_filter,mul_sum,mul_sum,sum_mul]
    rw [show Q.card*x.scale = ∑ _p ∈ Q, x.scale by simp,← sum_add_distrib]
    apply sum_le_sum
    intro p hp
    have u := (h.flows p hp).bound
    split <;> omega
  have u := h.half
  apply Nat.le_of_mul_le_mul_right _ h.positive
  rw [mul_assoc 4]
  rw [mul_assoc 3] at b
  omega

omit [Fintype V] in
theorem advance {s u v : V} (m : u ∈ layer G s d) (h : u = v ∨ (u,v) ∈ G) :
    v ∈ layer G s (d+1) := by
  rcases h with rfl|e
  · exact layer_mono _ _ _ m
  exact mem_union_right _ (mem_image.mpr ⟨(u,v),mem_filter.mpr ⟨e,m⟩,rfl⟩)

omit [Fintype V] in
theorem later {i : ℕ} {s : V} (le : i ≤ d) : layer G s i ⊆ layer G s d := by
  induction le with
  | refl => rfl
  | step h ih => exact ih.trans (layer_mono _ _ _)

theorem prev (h : Commodity G d x p) {i : ℕ} (le : i ≤ d) {v : V} (hv : 0 < x.pos p i v) :
    v ∈ layer G p.1 i := by
  induction i generalizing v with
  | zero =>
    rw [h.start,point] at hv
    split at hv
    next eq => exact eq.symm ▸ layer_start _ _ _
    omega
  | succ i ih =>
    have a := h.move i le
    rw [← a.receive] at hv
    obtain ⟨u,_,m⟩ := exists_ne_zero_of_sum_ne_zero hv.ne'
    have b : 0 < x.pos p i u := by
      rw [← a.send]
      exact (Nat.pos_of_ne_zero m).trans_le (single_le_sum (f := fun w => x.flux p i (u,w))
        (fun _ _ => Nat.zero_le _) (mem_univ v))
    exact advance (ih (by omega) b) (a.arcs u v (Nat.pos_of_ne_zero m))

theorem post (h : Commodity G d x p) (j i : ℕ) (eq : i+j = d) {u : V}
    (hu : 0 < x.pos p i u) : u ∈ layer (rev G) p.2 j := by
  induction j generalizing i u with
  | zero =>
    rw [show i = d by omega,h.finish,point] at hu
    split at hu
    next e => exact e.symm ▸ layer_start _ _ _
    omega
  | succ j ih =>
    have a := h.move i (by omega)
    rw [← a.send] at hu
    obtain ⟨v,_,m⟩ := exists_ne_zero_of_sum_ne_zero hu.ne'
    have b : 0 < x.pos p (i+1) v := by
      rw [← a.receive]
      exact (Nat.pos_of_ne_zero m).trans_le (single_le_sum (f := fun w => x.flux p i (w,v))
        (fun _ _ => Nat.zero_le _) (mem_univ u))
    exact advance (ih (i+1) (by omega) b)
      ((a.arcs u v (Nat.pos_of_ne_zero m)).imp Eq.symm (fun m => mem_rev.mpr m))

def support (x : LP V) (d : ℕ) (p : V × V) :=
  (range (d+1)).biUnion fun i => univ.filter fun v => 0 < x.pos p i v

theorem near (h : Commodity G d x p) {v : V} (hv : v ∈ support x d p) :
    v ∈ layer G p.1 d ∧ v ∈ layer (rev G) p.2 d := by
  obtain ⟨i,hi,m⟩ := mem_biUnion.mp hv
  have b := (mem_filter.mp m).2
  have u : i ≤ d := Nat.le_of_lt_succ (mem_range.mp hi)
  exact ⟨later u (prev h u b),later (Nat.sub_le d i) (post h (d-i) i (by omega) b)⟩

def outside (U : Finset V) (a : V → ℕ) := ∑ u : V, if u ∈ U then 0 else a u

theorem out_point (U : Finset V) (s : V) (z : ℕ) :
    outside U (point s z) = if s ∈ U then 0 else z := by
  unfold outside point
  rw [sum_eq_single s]
  · simp
  · intro v _ h; simp [h]
  simp

theorem transport (h : Commodity G d x p) (U : Finset V) {i : ℕ} (hi : i < d) :
    outside U (x.pos p (i+1)) ≤ outside U (x.pos p i) +
      ∑ e ∈ Thin.cut G (support x d p) U, x.flux p i e := by
  let f := x.flux p i
  let C := Thin.cut G (support x d p) U
  have a := h.move i hi
  have l : outside U (x.pos p (i+1)) =
      ∑ e : V × V, if e.2 ∈ U then 0 else f e := by
    rw [Fintype.sum_prod_type,sum_comm]
    apply sum_congr rfl
    intro v _
    by_cases t : v ∈ U <;> simp [t,f,a.receive]
  have r : outside U (x.pos p i) =
      ∑ e : V × V, if e.1 ∈ U then 0 else f e := by
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro u _
    by_cases t : u ∈ U <;> simp [t,f,a.send]
  have b : (∑ e ∈ C, f e) = ∑ e : V × V, if e ∈ C then f e else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [l,r,b,← sum_add_distrib]
  apply sum_le_sum
  rintro ⟨u,v⟩ _
  by_cases m : v ∈ U
  · simp [m]
  by_cases n : u ∈ U
  · by_cases z : f (u,v) = 0
    · simp [z]
    have t := (a.arcs u v (Nat.pos_of_ne_zero z)).resolve_left (fun e => m (e ▸ n))
    have w : v ∈ support x d p := by
      refine mem_biUnion.mpr ⟨i+1,mem_range.mpr (by omega),mem_filter.mpr ⟨mem_univ _,?_⟩⟩
      rw [← a.receive]
      exact (Nat.pos_of_ne_zero z).trans_le (single_le_sum (f := fun w => f (w,v))
        (fun _ _ => Nat.zero_le _) (mem_univ u))
    have y : (u,v) ∈ C := mem_filter.mpr ⟨t,n,w,m⟩
    simp [m,n,y]
  simp [m,n]

theorem cut_bound (h : Commodity G d x p) (U : Finset V)
    (start : p.1 ∈ U) (stop : p.2 ∉ U) :
    x.value p ≤ x.cost (Thin.cut G (support x d p) U) := by
  let C := Thin.cut G (support x d p) U
  have step (j : ℕ) (le : j ≤ d) :
      outside U (x.pos p j) ≤ ∑ i ∈ range j, ∑ e ∈ C, x.flux p i e := by
    induction j with
    | zero => simp [h.start,out_point,start]
    | succ j ih =>
      rw [sum_range_succ]
      exact (transport h U le).trans (Nat.add_le_add_right (ih (by omega)) _)
  have z := step d le_rfl
  rw [h.finish,out_point,ite_eq_right stop,sum_comm] at z
  apply z.trans
  apply sum_le_sum
  intro e he
  obtain ⟨m,t,_,a⟩ := mem_filter.mp he
  exact h.load e m (fun eq => a (eq ▸ t))
end ReachabilityPreservers.Rounding
