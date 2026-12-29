import PathDiscrepancy.TreeColor

/-! Table 2. A separate real arc restriction in each orientation.
A rooted undirected tree supports both directions. Deleting arcs
only reduces the set of simple paths under consideration. -/
namespace PathDiscrepancy.Tree
variable {V : Type*} [DecidableEq V] {a : V → V → Prop} {r : V} {b : V → List V}

omit [DecidableEq V] in
theorem two_legs (g : Rooted a r b) (f : V × V → ℤ) (up dn : V → ℤ)
    (bu : ∀ x, 0 ≤ up x ∧ up x ≤ 1) (bd : ∀ x, 0 ≤ dn x ∧ dn x ≤ 1)
    (step : ∀ x y, down b x y →
      f (y,x) = up y - up x ∧ f (x,y) = dn y - dn x)
    (x : V) (t : List V) (nd : (x::t).Nodup) (walk : (x::t).IsChain a) :
    ∃ z : V, -2 ≤ ((pairs (x::t)).map f).sum - up x - dn z ∧
      ((pairs (x::t)).map f).sum - up x - dn z ≤ 0 ∧
      (∀ v, down b v x → v ∉ x::t → ((pairs (x::t)).map f).sum = dn z - dn x) := by
  induction t generalizing x with
  | nil =>
    have := bu x
    have := bd x
    refine ⟨x,?_,?_,fun _ _ _ => ?_⟩ <;> simp [pairs] <;> omega
  | cons y t ih =>
    obtain ⟨fresh,simple⟩ := List.nodup_cons.mp nd
    obtain ⟨adj,chain⟩ := List.isChain_cons_cons.mp walk
    obtain ⟨z,lo,hi,leg⟩ := ih y simple chain
    have eq : ((pairs (x::y::t)).map f).sum = f (x,y) + ((pairs (y::t)).map f).sum := rfl
    rw [eq]
    have ne : x ≠ y := fun e => fresh (List.mem_cons.mpr (.inl e))
    rcases g.orient adj ne with h|h
    · have val := leg x h fresh
      have := (step x y h).2
      have := bu x
      have := bd x
      exact ⟨z,by omega,by omega,fun _ _ _ => by omega⟩
    · have := (step y x h).1
      refine ⟨z,by omega,by omega,fun v k f => ?_⟩
      exact False.elim (f (by rw [k.parent g h]; simp))

theorem arc (g : Rooted a r b) (Y : Finset (V × V)) :
    ∃ c : V × V → Bool, ∀ p : List V, p.Nodup → p.IsChain a →
      |linearAnswer Y (pairs p).toFinset c| ≤ 2 := by
  classical
  let U := fun x => parity Y (pairs (b x))
  let D := fun x => parity Y ((pairs (b x)).map Prod.swap)
  let c := fun e : V × V => if down b e.2 e.1 then decide (U e.1 = 1) else decide (D e.2 = 1)
  have step : ∀ x y, down b x y →
      term Y c (y,x) = U y - U x ∧ term Y c (x,y) = D y - D x := by
    intro x y h
    have reverse : ¬ down b y x := by
      intro k
      have u := congrArg List.length h
      have v := congrArg List.length k
      simp only [List.length_cons] at u v
      omega
    have eq : pairs (b y) = (y,x)::pairs (b x) := by
      obtain ⟨t,e⟩ := List.head?_eq_some_iff.mp (g.path x).1
      rw [show b y = y::b x from h,e]
      rfl
    constructor
    · simp only [U,eq]
      exact parity_step Y c _ _ (by simp [c,h,U,eq])
    · simp only [D,eq,List.map_cons,Prod.swap_prod_mk]
      exact parity_step Y c _ _ (by simp [c,reverse,D,eq])
  refine ⟨c,fun p nd hp => ?_⟩
  rw [answer _ _ _ (pairs_nodup nd)]
  cases p with
  | nil => simp [pairs]
  | cons x t =>
    obtain ⟨z,lo,hi,_⟩ := two_legs g (term Y c) U D (fun _ => parity_bound _ _)
      (fun _ => parity_bound _ _) step x t nd hp
    have p : 0 ≤ U x ∧ U x ≤ 1 := parity_bound _ _
    have q : 0 ≤ D z ∧ D z ≤ 1 := parity_bound _ _
    rw [abs_le]
    omega

end PathDiscrepancy.Tree
