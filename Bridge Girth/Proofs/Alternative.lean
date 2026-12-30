import ExchangeCost
set_option autoImplicit false
namespace Bridge.Clean.Hop.Cone
variable {X Y : Type} {l t : List Y} {a : Y}

abbrev Form (X : Type) := (X → Int) → Int

def Hom (f : Form X) :=
  ∀ (r s : Int) (u v : X → Int), f (fun i => r*u i + s*v i) = r*f u + s*f v

variable {F : Y → Form X} {f g : Form X}
def solves (F : Y → Form X) (l : List Y) (u : X → Int) := ∀ y ∈ l, 0 < F y u

def eval (F : Y → Form X) (l : List Y) (u : X → Int) := (l.map (fun y => F y u)).sum

def Balance (F : Y → Form X) (l : List Y) :=
  ∃ t : List Y, t≠[] ∧ t ⊆ l ∧ ∀ u, eval F t u = 0

@[simp] theorem eval_cons (u : X → Int) :
    eval F (a::l) u = F a u + eval F l u := by simp [eval]

theorem repeatCost (F : Y → Form X) (n : Nat) (u : X → Int) :
    eval F (List.replicate n a) u = (n:Int)*F a u := by
  induction n with
  | zero => simp [eval]
  | succ n ih => rw [List.replicate_succ,eval_cons,ih,Int.natCast_succ,Int.add_mul,Int.one_mul]; omega

theorem pos {u : X → Int} (h : solves F l u) (sub' : t ⊆ l) (nt : t ≠ []) :
    0 < eval F t u := by
  induction t with
  | nil => contradiction
  | cons x t ih =>
    rw [eval_cons]
    have b := h x (sub' (by simp))
    by_cases z : t = []
    · subst t; simpa [eval] using b
    exact Int.add_pos b (ih (fun _ m => sub' (List.mem_cons_of_mem _ m)) z)

theorem excludes {u : X → Int} (h : solves F l u) : ¬ Balance F l := by
  rintro ⟨_,nt,st,b⟩
  have := pos h st nt
  rw [b] at this; omega

def tilt (f : Form X) (z : X → Int) (g : Form X) : Form X :=
  fun u => f z*g u - g z*f u

theorem tilted (hf : Hom f) (hg : Hom g) (z : X → Int) : Hom (tilt f z g) := by
  intro r s u v
  unfold tilt
  rw [hf,hg,Int.mul_add,Int.mul_add,Int.mul_sub,Int.mul_sub,
    Int.mul_left_comm (f z) r,Int.mul_left_comm (f z) s,
    Int.mul_left_comm (g z) r,Int.mul_left_comm (g z) s]
  omega

theorem evalTilt (F : Y → Form X) (z u : X → Int) :
    eval (fun y => tilt f z (F y)) l u = f z * eval F l u - eval F l z * f u := by
  induction l with
  | nil => simp [eval]
  | cons y l ih =>
    rw [eval_cons,ih,eval_cons,eval_cons,Int.mul_add,Int.add_mul]
    unfold tilt; omega

theorem repeatList (F : Y → Form X) {b c : Int} (hb : 0 < b) (hc : 0 < c)
    (st : t ⊆ l) (zero : ∀ u, b*eval F t u + c*F a u = 0) :
    Balance F (a::l) := by
  let L := (List.replicate b.toNat t).flatten
  have cost : ∀ u, eval F L u = b*eval F t u := by
    have aux : ∀ (n : Nat) u, eval F (List.replicate n t).flatten u =
        (n:Int)*eval F t u := by
      intro n u
      induction n with
      | zero => simp [eval]
      | succ n ih =>
        rw [List.replicate_succ,List.flatten_cons,Int.natCast_succ,Int.add_mul,Int.one_mul]
        unfold eval at *
        rw [List.map_append,List.sum_append,ih]; omega
    intro u
    simpa only [L,Int.toNat_of_nonneg (show 0≤b by omega)] using aux b.toNat u
  refine ⟨L ++ List.replicate c.toNat a,?_,?_,?_⟩
  · intro e
    have h := congrArg List.length e
    simp at h; omega
  · intro y m
    rcases List.mem_append.mp m with p|p
    · obtain ⟨z,mz,hz⟩ := List.mem_flatten.mp p
      have eq := (List.mem_replicate.mp mz).2
      subst z; exact List.mem_cons_of_mem _ (st hz)
    have eq := (List.mem_replicate.mp p).2
    exact List.mem_cons.mpr (.inl eq)
  intro u
  have plus : eval F (L ++ List.replicate c.toNat a) u =
      eval F L u + eval F (List.replicate c.toNat a) u := by
    unfold eval; rw [List.map_append,List.sum_append]
  rw [plus,cost,repeatCost,Int.toNat_of_nonneg (by omega)]
  exact zero u

end Bridge.Clean.Hop.Cone
