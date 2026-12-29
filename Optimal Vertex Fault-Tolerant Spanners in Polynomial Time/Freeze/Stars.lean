import Freeze.Short
noncomputable section
namespace PolynomialVFT.Freeze.Stars
open SimpleGraph Finset VFTSpanners
attribute [local instance] Classical.propDecidable

abbrev P (r : ℕ) := Fin r ⊕ Fin r
abbrev V (r : ℕ) := Bool × Option (P r)
variable {r : ℕ} {A h : ℝ}

def hub (s : Bool) : V r := (s,none)
def endpt (s : Bool) (p : P r) : V r := (s,some p)
def arm (s : Bool) (i : Fin r) := endpt s (.inl i)
def leaf (s : Bool) (i : Fin r) := endpt s (.inr i)
def spoke (s : Bool) (p : P r) := s(hub s,endpt s p)
def bridge (i : Fin r) := s(arm false i,arm true i)

def stem (A h : ℝ) : P r → ℝ
  | .inl i => A+2*r-i.val
  | .inr _ => h
def wire (A : ℝ) (i : Fin r) := 2*A+i.val
def total (A : ℝ) (i : Fin r) := 4*A+4*r-i.val
def both (A : ℝ) : P r → P r → ℝ
  | .inl i,.inl j => 2*A+(i.val+j.val:ℝ)/2
  | _,_ => 2*A+r+1/3
def price (A h : ℝ) : Option (P r) → Option (P r) → ℝ
  | none,none => 1
  | none,some p | some p,none => stem A h p
  | some p,some q => both A p q
def cost (A h : ℝ) : Sym2 (V r) → ℝ :=
  Sym2.lift ⟨fun a b => price A h a.2 b.2,by
    rintro ⟨s,_|p⟩ ⟨t,_|q⟩
    · rfl
    · rfl
    · rfl
    cases p <;> cases q <;> simp [price,both,add_comm]⟩

@[simp] theorem ray (s : Bool) (p : P r) : cost A h (spoke s p) = stem A h p := rfl
@[simp] theorem cross (i : Fin r) : cost A h (bridge i) = wire A i := by
  change 2*A+(i.val+i.val:ℝ)/2 = _
  unfold wire
  ring

structure Scale (r : ℕ) (A h : ℝ) : Prop where
  wide : 4*(r:ℝ) < A
  pos : 0 < h
  low : h ≤ A

theorem lt (i : Fin r) : (i.val : ℝ) < r := by exact_mod_cast i.isLt

theorem size (r : ℕ) : Fintype.card (V r) = 4*r+2 := by
  simp [V,P]
  omega

theorem span (a : Scale r A h) (p : P r) :
    0 < stem A h p ∧ stem A h p < 2*A := by
  cases p with
  | inl i => unfold stem; constructor <;> linarith [lt i,a.wide,a.low,a.pos]
  | inr i => exact ⟨a.pos,by unfold stem; linarith [a.low,a.pos]⟩

theorem positive (a : Scale r A h) (e : Sym2 (V r)) : 0 < cost A h e := by
  have hA := a.pos.trans_le a.low
  induction e using Sym2.ind with
  | _ x y =>
    change 0 < price A h x.2 y.2
    cases x.2 with
    | none =>
      cases y.2 with
      | none => exact zero_lt_one
      | some p => exact (span a p).1
    | some p =>
      cases y.2 with
      | none => exact (span a p).1
      | some q => cases p <;> cases q <;> simp only [price,both] <;> positivity

def stage (j : ℕ) : Labels (V r) :=
  univ.filter fun e => (∃ s p, e = spoke s p) ∨ ∃ i, i.val < j ∧ e = bridge i

theorem mem {j : ℕ} {e : Sym2 (V r)} :
    e ∈ stage j ↔ (∃ s p, e = spoke s p) ∨ ∃ i : Fin r, i.val < j ∧ e = bridge i :=
  by simp [stage]

theorem nodiag {j : ℕ} {e : Sym2 (V r)} (he : e ∈ stage j) : ¬ e.IsDiag := by
  rcases mem.mp he with ⟨s,p,rfl⟩ | ⟨i,_,rfl⟩ <;> simp [spoke,bridge,arm,hub,endpt]

theorem next (i : Fin r) :
    stage (i.val+1) = insert (bridge i) (stage i.val) := by
  ext e
  rw [mem_insert,mem,mem]
  constructor
  · rintro (h|⟨j,hj,rfl⟩)
    · exact .inr (.inl h)
    by_cases h : j = i
    · exact .inl (by rw [h])
    exact .inr (.inr ⟨j,by omega,rfl⟩)
  rintro (rfl|h|⟨j,hj,rfl⟩)
  · exact .inr ⟨i,by omega,rfl⟩
  · exact .inl h
  exact .inr ⟨j,by omega,rfl⟩

end PolynomialVFT.Freeze.Stars
