import Catalogues
set_option autoImplicit false
namespace Bridge.Clean
variable {X Y : Type} {s : List X} {l : List Y}

theorem scaleDraw (c b : Nat) (l : List Y) (f : List Y → Nat) :
    draw c l (fun t => b*f t) = b*draw c l f := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    rw [draw,draw,ih,ih,Nat.mul_add b,Nat.mul_left_comm c b]

theorem unitDraw (c : Nat) (nd : l.Nodup) (y : Y) (hy : y ∈ l) :
    (c+1)*draw c l (hit l (· = y)) = (c+1)^l.length := by
  have one : count l (· = y) = 1 := by
    have same : select l (· = y) = [y] := by
      have upper : (select l (· = y)).length ≤ [y].length := by
        apply (sub.nodup nd).length_le_of_subset
        intro z hz
        exact List.mem_singleton.mpr (sel.mp hz).2
      have m : y ∈ select l (· = y) := sel.mpr ⟨hy,rfl⟩
      revert upper m
      generalize select l (· = y) = u
      match u with
      | [] => simp
      | [x] => simp; exact Eq.symm
      | x::z::u => simp
    rw [count,same]; rfl
  have total := part l (· = y)
  rw [one,Nat.add_comm] at total
  rw [drawHit nd,← Nat.pow_succ',Nat.succ_eq_add_one,total]

noncomputable def weight (s : List X) (f : X → Y) (t : List Y) :=
  count s (fun x => f x ∈ t)

theorem weightDraw (c : Nat) (nd : l.Nodup) (f : X → Y) (fits : ∀ x ∈ s, f x ∈ l) :
    (c+1)*draw c l (weight s f) = (c+1)^l.length*s.length := by
  induction s with
  | nil => simp [show weight ([] : List X) f = fun _ => 0 by funext t; simp [weight,count,select],drawConst]
  | cons x s ih =>
    have mem := fits x (by simp)
    have eq : weight (x::s) f = fun t => weight s f t + hit l (· = f x) t := by
      funext t
      have test : survives l (· = f x) t ↔ f x ∈ t :=
        ⟨fun h => h _ mem rfl,fun h _ _ e => e.symm ▸ h⟩
      by_cases a : f x ∈ t <;> simp [weight,hit,count,select,test,a]
    rw [eq,drawAdd,Nat.mul_add,unitDraw c nd _ mem,ih (fun y hy => fits y (by simp [hy])),
      List.length_cons,Nat.mul_succ]

theorem weightedBound (nd : l.Nodup) (f : X → Y) (fits : ∀ x ∈ s, f x ∈ l)
    (pool : List (Y → Prop)) (c m I : Nat)
    (large : ∀ R ∈ pool, m ≤ count l R) (few : 2*(c+1)*pool.length ≤ (c+1)^m)
    (safe : ∀ t : List Y, t.Sublist l → (∀ R ∈ pool, ¬ survives l R t) → weight s f t ≤ I) :
    s.length ≤ 2*(c+1)*I := by
  have price : 2*(c+1)*risk l c pool ≤ (c+1)^l.length := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (c+1)^m from Nat.pow_pos (by omega))
    rw [Nat.mul_left_comm]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (riskBound large c))
    rw [Nat.mul_left_comm,Nat.mul_comm ((c+1)^m)]
    exact Nat.mul_le_mul_left _ few
  have upper : ∀ t : List Y, t.Sublist l → weight s f t ≤ I + s.length*waste l t pool := by
    intro t tl
    by_cases yes : ∀ R ∈ pool, ¬ survives l R t
    · exact Nat.le_trans (safe t tl yes) (Nat.le_add_right _ _)
    have pos : 0 < waste l t pool := by
      apply Nat.lt_of_not_ge
      intro zero
      apply yes
      intro R mem hitR
      have mem' : R ∈ select pool (fun R => survives l R t) := sel.mpr ⟨mem,hitR⟩
      have pos : 0 < waste l t pool := List.length_pos_of_mem mem'
      omega
    exact Nat.le_trans sub.length_le (Nat.le_trans (Nat.le_mul_of_pos_right s.length pos)
      (Nat.le_add_left _ _))
  have av := drawMono c upper
  rw [drawAdd,drawConst,scaleDraw,drawWaste nd] at av
  have line := Nat.mul_le_mul_left (2*(c+1)) av
  rw [Nat.mul_add (2*(c+1)),Nat.mul_assoc 2 (c+1) (draw _ _ _),weightDraw c nd f fits,
    Nat.mul_left_comm (2*(c+1)) ((c+1)^l.length),
    Nat.mul_left_comm (2*(c+1)) s.length] at line
  have cost := Nat.mul_le_mul_left s.length price
  rw [Nat.mul_comm s.length ((c+1)^l.length)] at cost
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (c+1)^l.length from Nat.pow_pos (by omega))
  omega
end Bridge.Clean
