import VeryFaulty.Routes
namespace VeryFaulty.Detour
open Finset
abbrev Group (d : ℕ) := Fin d × Fin d × Fin (d^2)
abbrev Job (d r : ℕ) := Group d × Fin r × Fin r
abbrev Point := ℕ × ℕ
def K (r : ℕ) := r*r
def M (d r : ℕ) := d^4 * K r

variable {d r : ℕ}
def slope (g : Group d) := d+g.1.val
def X (g : Group d) := g.2.1.val
def Y (g : Group d) := g.2.2.val
noncomputable def number (g : Group d) := (Fintype.equivFin (Group d) g).val
def w (z : Job d r) := r*z.2.1.val+z.2.2.val
abbrev row (z : Job d r) := (z.1,z.2.1)
abbrev col (z : Job d r) := (z.1,z.2.2)
noncomputable def off (z : Job d r) := number z.1*K r
noncomputable def rank (z : Job d r) := off z+w z
noncomputable def slot (z : Job d r) := 2*(rank z+off z)
theorem sizeG (d : ℕ) : Fintype.card (Group d) = d^4 := by
  simp [Group]; ring
theorem posK (z : Job d r) : 0 < K r := by
  have : 0 < r := Nat.zero_lt_of_lt z.2.1.isLt
  unfold K; positivity
theorem small (z : Job d r) : w z < K r := by
  have := Nat.mul_le_mul_left r (show z.2.1.val+1 ≤ r from z.2.1.isLt)
  rw [Nat.mul_succ] at this
  unfold K w; omega
theorem split_w {a b : Job d r} (eq : w a = w b) : a.2 = b.2 := by
  unfold w at eq
  rcases lt_trichotomy a.2.1.val b.2.1.val with h|h|h
  · have := Nat.mul_le_mul_left r (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at this; omega
  · rw [h] at eq
    exact Prod.ext (Fin.ext h) (Fin.ext (by omega))
  · have := Nat.mul_le_mul_left r (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at this; omega
theorem inside (z : Job d r) : rank z < M d r ∧ K r ≤ M d r ∧ slot z ≤ 4*M d r := by
  have hn : number z.1 < d^4 := by
    rw [← sizeG]; exact (Fintype.equivFin _ z.1).isLt
  have := Nat.mul_le_mul_right (K r) (Nat.succ_le_of_lt hn)
  rw [Nat.succ_mul] at this
  have := small z
  unfold M slot rank off; omega

theorem same_or_gap {u v : Job d r} (h : rank u ≤ rank v) :
    u.1 = v.1 ∨ off u + K r ≤ off v := by
  have := small u
  have := small v
  unfold rank off at *
  rcases lt_trichotomy (number u.1) (number v.1) with l|e|l
  · right; simpa only [Nat.succ_mul] using Nat.mul_le_mul_right (K r) (Nat.succ_le_of_lt l)
  · exact .inl ((Fintype.equivFin _).injective (Fin.ext e))
  · have := Nat.mul_le_mul_right (K r) (Nat.succ_le_of_lt l)
    rw [Nat.succ_mul] at this; omega
theorem rank_inj : Function.Injective (rank (d := d) (r := r)) := by
  intro u v e
  rcases same_or_gap e.le with h|h
  · apply Prod.ext h
    apply split_w
    unfold rank off at e
    rw [h] at e; omega
  · have := small u; unfold rank at e; omega

def go (p : Point) (a i : ℕ) : Point := (p.1+i*a,p.2+i*a^2)
def start (z : Job d r) : Point := (X z.1,Y z.1+w z*slope z.1^2)
def loc (z : Job d r) (i : ℕ) := go (start z) (slope z.1) i
def step (z : Job d r) (i : ℕ) := (loc z i,loc z (i+1))
@[simp] theorem lzero (z : Job d r) : loc z 0 = start z := by simp [loc,go]
theorem lsucc (z : Job d r) (i : ℕ) :
    loc z (i+1) = go (loc z i) (slope z.1) 1 := by
  simp [loc,go,Nat.succ_mul,add_assoc]
theorem xpos (g : Group d) : X g < slope g := by unfold X slope; omega
theorem ypos (g : Group d) : Y g < slope g ^ 2 :=
  lt_of_lt_of_le g.2.2.isLt (Nat.pow_le_pow_left (by unfold slope; omega) _)

theorem pieces {x y u v a : ℕ} (hx : x < a) (hy : y < a)
    (he : x+u*a = y+v*a) : x=y ∧ u=v := by
  rcases lt_trichotomy u v with h|h|h
  · have := Nat.mul_le_mul_right a (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at this; omega
  · subst v; omega
  · have := Nat.mul_le_mul_right a (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at this; omega

theorem unique_step : Function.Injective (fun z : Job d r × Fin (K r) => step z.1 z.2.val) := by
  rintro ⟨u,i⟩ ⟨v,j⟩ h
  change (loc u i.val,loc u (i.val+1)) = (loc v j.val,loc v (j.val+1)) at h
  obtain ⟨he,ht⟩ := Prod.mk.inj h
  rw [lsucc,lsucc,he] at ht
  have hs : slope u.1 = slope v.1 := by simpa [go] using congrArg Prod.fst ht
  have ex : X u.1 + i.val*slope u.1 = X v.1 + j.val*slope v.1 := congrArg Prod.fst he
  rw [hs] at ex
  obtain ⟨hx,hi⟩ := pieces (hs ▸ xpos u.1 : X u.1 < slope v.1) (xpos v.1) ex
  obtain rfl := Fin.ext hi
  have ey := congrArg Prod.snd he
  simp only [loc,go,start,hs,Nat.add_right_cancel_iff] at ey
  obtain ⟨hy,hw⟩ := pieces (by rw [←hs]; exact ypos u.1 : Y u.1 < slope v.1^2) (ypos v.1) ey
  refine Prod.ext (Prod.ext ?_ (split_w hw)) rfl
  exact Prod.ext (Fin.ext (Nat.add_left_cancel hs)) (Prod.ext (Fin.ext hx) (Fin.ext hy))

end VeryFaulty.Detour
