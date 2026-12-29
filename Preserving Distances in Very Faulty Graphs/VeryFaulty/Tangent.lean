import VeryFaulty.Matching
set_option synthInstance.maxSize 4096
namespace VeryFaulty.Unit.Tangent
open Sum Finset
abbrev Group (h : ℕ) := Fin h × Fin (h^3)
abbrev Label (U : Type) (h : ℕ) := U × Fin h
abbrev Point (h : ℕ) := Fin (2*h^2) × Fin (4*h^3)
abbrev V (C U : Type) (h : ℕ) :=
  (Label U h ⊕ Label U h) ⊕ C × Fin (h+1) × Point h
abbrev PathId (C : Type) (h : ℕ) := C × Group h × Fin h × Fin h

variable {h : ℕ} {C U : Type}
def start (r s : Fin h) := h*r.val+s.val
theorem start_lt (r s : Fin h) : start r s < h^2 := by
  have := Nat.mul_le_mul_left h (show r.val+1 ≤ h from r.isLt)
  rw [Nat.mul_succ] at this
  unfold start; rw [sq]; omega

theorem digits {r s u v : Fin h} (e : start r s = start u v) : r = u ∧ s = v := by
  unfold start at e
  rcases lt_trichotomy r.val u.val with l|l|l
  · have := Nat.mul_le_mul_left h (show r.val+1 ≤ u.val from l)
    rw [Nat.mul_succ] at this; omega
  · obtain rfl := Fin.ext l
    exact ⟨rfl,Fin.ext (Nat.add_left_cancel e)⟩
  · have := Nat.mul_le_mul_left h (show u.val+1 ≤ r.val from l)
    rw [Nat.mul_succ] at this; omega

def pos (a : Group h) (r s : Fin h) (i : Fin (h+1)) : Point h :=
  (⟨start r s + i.val*a.1.val,by
     have := Nat.mul_le_mul (show i.val ≤ h by omega) a.1.isLt.le
     have := start_lt r s
     rw [sq] at *; omega⟩,
   ⟨a.2.val + 2*(a.1.val*start r s) + i.val*a.1.val^2,by
     have u := Nat.mul_le_mul a.1.isLt.le (start_lt r s).le
     have v := Nat.mul_le_mul (show i.val ≤ h by omega) (Nat.pow_le_pow_left a.1.isLt.le 2)
     rw [← pow_succ',show 2+1=3 from rfl] at u v
     omega⟩)

theorem identify {a b : Group h} {r s u v : Fin h} {i : Fin (h+1)}
    (e : pos a r s i = pos b u v i) (eq : a.1 = b.1) : a = b ∧ r = u ∧ s = v := by
  have p := congrArg Fin.val (Prod.mk.inj e).1
  have q := congrArg Fin.val (Prod.mk.inj e).2
  simp only [eq] at p q
  have h₀ := Nat.add_right_cancel p
  rw [h₀] at q
  exact ⟨Prod.ext eq (Fin.ext (Nat.add_right_cancel (Nat.add_right_cancel q))),digits h₀⟩

def site (w : PathId C h) (i : Fin (h+1)) : V C U h :=
  inr (w.1,i,pos w.2.1 w.2.2.1 w.2.2.2 i)
def edge (w : PathId C h) (i : Fin h) : V C U h × V C U h :=
  (site w i.castSucc, site w i.succ)

theorem inj : Function.Injective (fun z : PathId C h × Fin h =>
    (edge z.1 z.2 : V C U h × V C U h)) := by
  rintro ⟨⟨c,a,r,s⟩,i⟩ ⟨⟨d,b,u,v⟩,j⟩ e
  simp only [edge,site,Prod.mk.injEq,inr.injEq] at e
  obtain ⟨⟨rfl,eq,p⟩,_,_,q⟩ := e
  obtain rfl : i = j := Fin.ext (congrArg (Fin.val (n:=h+1)) eq)
  have f := congrArg Fin.val (Prod.mk.inj p).1
  have g := congrArg Fin.val (Prod.mk.inj q).1
  simp only [Fin.val_castSucc,Fin.val_succ,Nat.succ_mul] at f g
  obtain ⟨rfl,rfl,rfl⟩ := identify p (Fin.ext (by omega))
  rfl

variable (M : Matching C (Group h) U)
def X (z : Label U h) : V C U h := inl (inl z)
def Y (z : Label U h) : V C U h := inl (inr z)
def x (w : PathId C h) := (M.left w.1 w.2.1,w.2.2.1)
def y (w : PathId C h) := (M.right w.1 w.2.1,w.2.2.2)

inductive Arc : V C U h → V C U h → Prop
  | enter (w : PathId C h) : Arc (X (x M w)) (site w 0)
  | step (w : PathId C h) (i : Fin h) : Arc (site w i.castSucc) (site w i.succ)
  | exit (w : PathId C h) : Arc (site w (Fin.last h)) (Y (y M w))

def level : V C U h → ℕ
  | inl (inl _) => 0
  | inl (inr _) => h+2
  | inr (_,i,_) => i.val+1
theorem graded {v w} (e : Arc M v w) : level w = level v + 1 := by cases e <;> rfl

variable [Fintype C] [Fintype U]
noncomputable def E : Edges (V C U h) := by
  classical
  exact univ.filter fun (v,w) => Arc M v w
theorem mem {v w} : (v,w) ∈ E M ↔ Arc M v w := by simp [E]

theorem clean : Clean (E M) := by
  intro v w a b
  have := graded M ((mem M).mp a)
  have := graded M ((mem M).mp b)
  omega

theorem separated : Separated (E M) X Y (h+2) := by
  have f : Feasible (E M) one level := by
    intro v w e
    have := graded M ((mem M).mp e)
    simp only [one]; omega
  intro i j d w
  simpa [level,X,Y] using potential f w

theorem route (w : PathId C h) : Walk (E M) one (X (x M w)) (Y (y M w)) (h+2) := by
  have p (i : Fin (h+1)) : Walk (E M) one (X (x M w)) (site w i) (i.val+1) := by
    induction i using Fin.induction with
    | zero => exact Walk.forward .nil ((mem M).mpr (.enter w))
    | succ i ih => exact ih.forward ((mem M).mpr (.step w i))
  exact (p (Fin.last h)).forward ((mem M).mpr (.exit w))
end VeryFaulty.Unit.Tangent
