import SubsetFT.SinglePair
/-! A failure of the first inclusion of Lemma 27 with a full-length block,
an internal failed vertex, unique routes to the target, and exact integer scale. -/
namespace SubsetFT.Escape
open Rect
abbrev V := Fin 31
inductive arc : Rel 31 where
  | line {i j : V} (suc : i.val+1 = j.val) (lim : j.val ≤ 27) : arc i j
  | enter : arc 0 28
  | stepA : arc 28 29
  | stepB : arc 29 30
  | exit : arc 30 3

def run (H : Rel 31) (a b : V) :=
  ∀ i j : V, a.val ≤ i.val → i.val+1 = j.val → j.val ≤ b.val → H i j
def side (H : Rel 31) := H 0 28 ∧ H 28 29 ∧ H 29 30 ∧ H 30 3
def state (H : Rel 31) (v : V) (a : Nat) :=
  (v.val ≤ 27 ∧ ((a = v.val ∧ run H 0 v) ∨ (3 ≤ v.val ∧ a = v.val+1 ∧ side H))) ∨
  (v = 28 ∧ a = 1 ∧ H 0 28) ∨ (v = 29 ∧ a = 2 ∧ H 0 28 ∧ H 28 29) ∨
    (v = 30 ∧ a = 3 ∧ H 0 28 ∧ H 28 29 ∧ H 29 30)

theorem classify {H : Rel 31} {v d} (sub : Sub H arc)
    (q : Walk H (unit 31) 0 v d) : state H v d := by
  induction q with
  | nil => exact .inl ⟨by decide,.inl ⟨rfl,by intro i j _ e z; change j.val ≤ 0 at z; omega⟩⟩
  | @step i j a _ e ih =>
    cases sub e with
    | line suc lim =>
      left
      refine ⟨lim,?_⟩
      rcases ih with ⟨_,⟨eq,r⟩|⟨le,k,b⟩⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩
      · left
        refine ⟨by unfold unit;omega,?_⟩
        intro x y l h m
        by_cases small : y.val ≤ i.val
        · exact r x y l h small
        have xi : x = i := Fin.ext (by omega)
        have yj : y = j := Fin.ext (by omega)
        rwa [xi,yj]
      · exact .inr ⟨by omega,by unfold unit; omega,b⟩
      all_goals subst i; have : (28:V).val = 28 := rfl; have : (29:V).val = 29 := rfl; have : (30:V).val = 30 := rfl; omega
    | enter | stepA | stepB | exit =>
      simp [state,unit,side] at ih ⊢ <;> grind

theorem segment {H : Rel 31} {a b : V} (le : a.val ≤ b.val) (r : run H a b) :
    Walk H (unit 31) a b (b.val-a.val) := by
  suffices ∀ k, ∀ y : V, a.val+k = y.val → y.val ≤ b.val →
      Walk H (unit 31) a y k from this _ b (by omega) (Nat.le_refl _)
  intro k
  induction k with
  | zero =>
    intro y eq _
    have : a = y := Fin.ext eq
    subst y; exact .nil
  | succ k ih =>
    intro y eq bound
    let x : V := ⟨a.val+k,by omega⟩
    have xx : x.val = a.val+k := rfl
    exact .step (ih x rfl (by omega)) (r x y (by omega) (by omega) bound)

theorem spine (v : V) (h : v.val ≤ 27) : Best arc (unit 31) 0 v v.val := by
  have r : run arc 0 v := fun _ _ _ eq le => arc.line eq (Nat.le_trans le h)
  refine ⟨segment (Nat.zero_le _) r,?_⟩
  intro d q
  have st := classify (fun _ _ e => e) q
  unfold state at st
  rcases st with ⟨_,⟨eq,_⟩|⟨_,eq,_⟩⟩|⟨e,_⟩|⟨e,_⟩|⟨e,_⟩ <;> first | omega | subst v; exfalso; revert h; decide

theorem lineTree (p : V → V) (h : Out arc (tree arc p) (unit 31) 0) :
    run (tree arc p) 0 27 := by
  have k := classify h.1 (h.2 (spine 27 (by decide)))
  simp [state] at k; exact k.2

theorem stay {d v} (q : Walk arc (unit 31) 1 v d) : 1 ≤ v.val ∧ v.val ≤ 27 := by
  induction q with
  | nil => decide
  | step _ e ih =>
    have : (28:V).val = 28 := rfl
    have : (29:V).val = 29 := rfl
    have : (30:V).val = 30 := rfl
    have : (0:V).val = 0 := rfl
    cases e <;> omega


theorem subtree (p : V → V) (h : Out arc (tree arc p) (unit 31) 0) (v : V) :
    Below arc (unit 31) 0 p 1 v ↔ 1 ≤ v.val ∧ v.val ≤ 27 := by
  constructor
  · rintro ⟨_,_,_,q,_⟩
    exact stay (q.mono h.1)
  rintro ⟨lo,hi⟩
  have r : run (tree arc p) 1 v := fun i j _ e m =>
    lineTree p h i j (Nat.zero_le _) e (Nat.le_trans m hi)
  refine ⟨_,_,spine 1 (by decide),segment lo r,?_⟩
  change Best arc (unit 31) 0 v (1+(v.val-1))
  rw [Nat.add_sub_of_le lo]
  exact spine _ hi

theorem population (p : V → V) (h : Out arc (tree arc p) (unit 31) 0) :
    (branch arc (unit 31) 0 p 1).length = 27 := by
  let f := fun v : V => decide (1 ≤ v.val ∧ v.val ≤ 27)
  have eq : branch arc (unit 31) 0 p 1 = (List.finRange 31).filter f := by
    unfold branch
    congr 1
    funext v
    simp [subtree p h v,f]
  rw [eq]
  unfold f; decide

def failed := cut arc (.vertex 2)
def interiorNodes : List V := [28,29,30]

theorem must_leave : Best failed (unit 31) 0 3 4 ∧
    ∀ H, Sub H failed → ∀ d, Walk H (unit 31) 0 3 d → d = 4 ∧ side H := by
  have all : ∀ H, Sub H failed → ∀ d, Walk H (unit 31) 0 3 d → d = 4 ∧ side H := by
    intro H sub d q
    have a := classify (fun _ _ e => (sub e).1) q
    have bad : ¬ run H 0 3 := fun r =>
      (sub (r 1 2 (by decide) (by decide) (by decide))).2.2 rfl
    have b : (3:V).val = 3 := rfl
    simpa [state,b,bad] using a
  have a : failed 0 28 := ⟨arc.enter,by simp [live]⟩
  have b : failed 28 29 := ⟨arc.stepA,by simp [live]⟩
  have c : failed 29 30 := ⟨arc.stepB,by simp [live]⟩
  have e : failed 30 3 := ⟨arc.exit,by simp [live]⟩
  exact ⟨⟨.step (.step (.step (.step .nil a) b) c) e,
    fun _ q => Nat.le_of_eq (all _ (fun _ _ e => e) _ q).1.symm⟩,all⟩


/-- On Q from 1 to 26 take w₀=1, w₁=10, w₂=19. Fault 2 occurs at
offset 1 of block 0 on the original route to target 3. -/
theorem lemma27_witness :
    Best arc (unit 31) 0 3 3 ∧ Best failed (unit 31) 0 3 4 ∧
    (∀ H, Sub H failed → ∀ d, Walk H (unit 31) 0 3 d → d = 4 ∧ side H) ∧
    Review.route failed (unit 31) 3 0 (interiorNodes ++ [3]) 4 ∧
    interiorNodes.length < 9 ∧ (∃ p, Out arc (tree arc p) (unit 31) 0) ∧
    ∀ p, Out arc (tree arc p) (unit 31) 0 →
      let T := tree arc p
      (branch arc (unit 31) 0 p 1).length^2 = 9^3 ∧
      Walk T (unit 31) 1 2 1 ∧ Walk T (unit 31) 2 3 1 ∧
      Walk T (unit 31) 3 10 7 ∧ Walk T (unit 31) 10 19 9 ∧ Walk T (unit 31) 19 26 7 ∧
      Below arc (unit 31) 0 p 1 3 ∧
      ∀ y, y ∈ interiorNodes → ¬Below arc (unit 31) 0 p 1 y := by
  refine ⟨spine 3 (by decide),must_leave.1,must_leave.2,?_,by decide,
    makeTree (positive _) 0,?_⟩
  · obtain ⟨a,b,c,e⟩ := (must_leave.2 failed (fun _ _ k => k) 4 must_leave.1.1).2
    exact ⟨a,3,⟨b,2,⟨c,1,⟨e,0,⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩
  intro p h T
  have path : ∀ i j : V, i.val ≤ j.val → j.val ≤ 27 →
      Walk T (unit 31) i j (j.val-i.val) := fun i j le lim =>
    segment le (fun x y _ e a => lineTree p h x y (Nat.zero_le _) e (Nat.le_trans a lim))
  refine ⟨by rw [population p h],path 1 2 (by decide) (by decide),
    path 2 3 (by decide) (by decide),path 3 10 (by decide) (by decide),
    path 10 19 (by decide) (by decide),path 19 26 (by decide) (by decide),
    (subtree p h 3).mpr (by decide),?_⟩
  intro y hy
  rw [subtree p h y]
  simp [interiorNodes] at hy
  rcases hy with rfl|rfl|rfl <;> decide
end SubsetFT.Escape
