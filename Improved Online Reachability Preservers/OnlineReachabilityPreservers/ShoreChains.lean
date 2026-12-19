import OnlineReachabilityPreservers.ShoreColor

/-! A center has long chains in both directions, with a prescribed
minimum rise in score on every edge. The two chains use the same
marked family, including all the witnesses away from the center's path. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Shore
open Finset HalfCrossing Comparison
variable {n p W g q : ℕ} {src rows out : Family n p} {f : Score n p}

def Rise (src rows : Family n p) (W g : ℕ) (f : Score n p) (i : Fin p) (x y : Fin n) :=
  Diagonal src rows W f i x y ∧ f i x + g ≤ f i y

def Center (src rows : Family n p) (W g q : ℕ) (f : Score n p) (i : Fin p) (x : Fin n) :=
  Run (Rise src rows W g f i) q x ∧ Run (flip (Rise src rows W g f i)) q x

theorem spaced {a b : ℕ} (lt : a < b) (eq : a % g = b % g) :
    a + g ≤ b := by
  have pa := Nat.mod_add_div a g
  have pb := Nat.mod_add_div b g
  have ab : a / g < b / g := by
    by_contra! h
    have := Nat.mul_le_mul_left g h
    omega
  have h := Nat.mul_le_mul_left g ab
  rw [Nat.mul_succ] at h
  omega

theorem paint_outside (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (out i).Sublist (rows i))
    (pg : 0 < g) (pq : 0 < q)
    (miss : ∀ i, ∀ x ∈ out i, ¬ Center src rows W g q f i x) :
    Paint src out W (g*(2*q)) f := by
  classical
  let E := Rise src rows W g f
  choose a ha using fun i => rank (E i) pq
  choose b hb using fun i => rank (flip (E i)) pq
  let C := Fin g × Bool × Fin q
  have card : Fintype.card C = g*(2*q) := by simp [C]
  let encode := Fintype.equivFinOfCardEq card
  let tag (i x) := if Run (E i) q x then (true,b i x) else (false,a i x)
  let color (i x) : C := (⟨f i x % g,Nat.mod_lt _ pg⟩,tag i x)
  refine ⟨fun i x => encode (color i x),?_⟩
  intro i x hx y hy edge eq
  have same := encode.injective eq
  have step : E i x y := by
    refine ⟨⟨edge.1,edge.2.1,?_⟩,spaced edge.2.1 (congrArg (fun c : C => c.1.val) same)⟩
    rcases edge.2.2 with ⟨s,⟨w,z,e⟩,bound⟩ | ⟨s,⟨z,v,e⟩,bound⟩
    · exact .inl ⟨s,⟨w,z,e.lift ss sub⟩,bound⟩
    exact .inr ⟨s,⟨z,v,e.lift ss sub⟩,bound⟩
  have id : tag i x = tag i y := congrArg Prod.snd same
  by_cases ax : Run (E i) q x <;> by_cases ay : Run (E i) q y <;> simp [tag,ax,ay] at id
  · exact hb i y x (fun t => miss i y hy ⟨ay,t⟩) (fun t => miss i x hx ⟨ax,t⟩) step id.symm
  exact ha i x y ax ay step id

theorem Center.span {i : Fin p} {x : Fin n} (h : Center src rows W g q f i x) :
    ∃ a b, f i a + q*g ≤ f i x ∧ f i x + q*g ≤ f i b := by
  have low {d y} (r : Run (flip (Rise src rows W g f i)) d y) :
      ∃ a, f i a + d*g ≤ f i y := by
    induction d generalizing y with
    | zero => exact ⟨y,by simp⟩
    | succ d ih =>
      obtain ⟨z,e,t⟩ := r
      obtain ⟨a,bound⟩ := ih t
      have step : f i z + g ≤ f i y := e.2
      exact ⟨a,by rw [Nat.succ_mul]; omega⟩
  have high {d y} (r : Run (Rise src rows W g f i) d y) :
      ∃ b, f i y + d*g ≤ f i b := by
    induction d generalizing y with
    | zero => exact ⟨y,by simp⟩
    | succ d ih =>
      obtain ⟨z,e,t⟩ := r
      obtain ⟨b,bound⟩ := ih t
      have step := e.2
      exact ⟨b,by rw [Nat.succ_mul]; omega⟩
  obtain ⟨a,ha⟩ := low h.2
  obtain ⟨b,hb⟩ := high h.1
  exact ⟨a,b,ha,hb⟩

end OnlineReachabilityPreservers.Shore
