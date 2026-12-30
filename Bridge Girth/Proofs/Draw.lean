import Residue
set_option autoImplicit false
namespace Bridge.Clean
variable {X : Type} {s t : List X} {c : Nat}

/-- Integer expectation numerator. Each item has one keep choice and
c discard choices. -/
def draw (c : Nat) : List X → (List X → Nat) → Nat
  | [], f => f []
  | x::s, f => c*draw c s f + draw c s (fun t => f (x::t))

theorem drawMono (c : Nat) {f g : List X → Nat}
    (le : ∀ t, t.Sublist s → f t ≤ g t) : draw c s f ≤ draw c s g := by
  induction s generalizing f g with
  | nil => exact le [] (List.Sublist.refl _)
  | cons x s ih =>
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (ih (fun t h => le t (h.cons x))))
      (ih (fun t h => le (x::t) (h.cons_cons x)))

theorem drawEq (c : Nat) {f g : List X → Nat}
    (eq : ∀ t, t.Sublist s → f t = g t) : draw c s f = draw c s g :=
  Nat.le_antisymm (drawMono c (fun t h => Nat.le_of_eq (eq t h)))
    (drawMono c (fun t h => Nat.le_of_eq (eq t h).symm))

theorem drawAdd (c : Nat) (s : List X) (f g : List X → Nat) :
    draw c s (fun t => f t + g t) = draw c s f + draw c s g := by
  induction s generalizing f g with
  | nil => rfl
  | cons x s ih =>
    simp only [draw,ih,Nat.mul_add]
    omega

theorem drawConst (c : Nat) (s : List X) (u : Nat) :
    draw c s (fun _ => u) = (c+1)^s.length * u := by
  induction s with
  | nil => simp [draw]
  | cons x s ih =>
    rw [draw,ih,List.length_cons,Nat.pow_succ',Nat.mul_assoc,Nat.succ_mul]

theorem drawSize (c : Nat) (s : List X) :
    (c+1)*draw c s List.length = (c+1)^s.length * s.length := by
  induction s with
  | nil => simp [draw]
  | cons x s ih =>
    rw [draw]
    have eq : draw c s (fun t => (x::t).length) =
        draw c s List.length + (c+1)^s.length := by
      simpa only [List.length_cons,drawConst,Nat.mul_one] using
        drawAdd c s List.length (fun _ => 1)
    rw [eq,← Nat.add_assoc,← Nat.succ_mul c,ih,List.length_cons,Nat.pow_succ',
      Nat.mul_succ,Nat.mul_add,← Nat.mul_assoc]

def survives (s : List X) (R : X → Prop) (t : List X) := ∀ x ∈ s, R x → x ∈ t

noncomputable def hit (s : List X) (R : X → Prop) (t : List X) : Nat := by
  classical
  exact if survives s R t then 1 else 0

theorem drawHit (nd : s.Nodup) (c : Nat) (R : X → Prop) :
    draw c s (hit s R) = (c+1)^(count s (fun x => ¬ R x)) := by
  induction s with
  | nil => simp [draw,hit,survives,count,select]
  | cons x s ih =>
    obtain ⟨nx,ns⟩ := List.nodup_cons.mp nd
    have common : ∀ t, survives (x::s) R (x::t) ↔ survives s R t := by
      intro t
      refine ⟨fun h y hy r => (List.mem_cons.mp (h y (by simp [hy]) r)).resolve_left
        (fun eq => nx (eq ▸ hy)),?_⟩
      intro h y hy r
      rcases List.mem_cons.mp hy with e|e
      · exact List.mem_cons.mpr (.inl e)
      exact List.mem_cons.mpr (.inr (h _ e r))
    have he : draw c s (fun t => hit (x::s) R (x::t)) = draw c s (hit s R) :=
      drawEq c (fun t _ => by
        by_cases h : survives s R t
        · simp [hit,h,(common t).mpr h]
        have no := mt (common t).mp h
        simp [hit,h,no])
    rw [draw,he]
    by_cases has : R x
    · have zero : draw c s (hit (x::s) R) = draw c s (fun _ => 0) := by
        apply drawEq
        intro t sublist
        have no : ¬ survives (x::s) R t := fun h => nx (sublist.subset (h x (by simp) has))
        simp [hit,no]
      rw [zero,drawConst,ih ns]
      simp [count,select,has]
    have missing : draw c s (hit (x::s) R) = draw c s (hit s R) := by
      apply drawEq
      intro t _
      have iff : survives (x::s) R t ↔ survives s R t := by
        simp only [survives,List.forall_mem_cons,has,false_implies,true_and]
      by_cases h : survives s R t
      · simp [hit,h,iff.mpr h]
      have no := mt iff.mp h
      simp [hit,h,no]
    rw [missing,ih ns]
    simp [count,select,has,Nat.pow_succ',Nat.succ_mul]

noncomputable def waste (s : List X) (t : List X) (pool : List (X → Prop)) :=
  count pool (fun R => survives s R t)
noncomputable def risk (s : List X) (c : Nat) (pool : List (X → Prop)) :=
  (pool.map (fun R => (c+1)^(count s (fun x => ¬ R x)))).sum

theorem drawWaste (nd : s.Nodup) (c : Nat) (pool : List (X → Prop)) :
    draw c s (fun t => waste s t pool) = risk s c pool := by
  induction pool with
  | nil => simp [waste,count,select,drawConst,risk]
  | cons R pool ih =>
    have eq : (fun t => waste s t (R::pool)) =
        (fun t => hit s R t + waste s t pool) := by
      funext t
      by_cases h : survives s R t <;> simp [waste,hit,count,select,h,Nat.add_comm]
    rw [eq,drawAdd,drawHit nd,ih]
    simp [risk]

end Bridge.Clean
