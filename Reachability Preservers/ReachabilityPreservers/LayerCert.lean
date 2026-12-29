import ReachabilityPreservers.LayerDecode
namespace ReachabilityPreservers.Network.Layer
open ReachabilityPreservers.Short.LP
variable {V : Type*} [LinearOrder V] [Fintype V]
abbrev Record (G Q : Graph V) (d : ℕ) := Code (Column G Q d) (Index G Q d)

variable {G Q : Graph V} {d : ℕ}
def right (p : Record G Q d) (i : Column G Q d) := p (some (some (.inl (.inr i))))
def left (p : Record G Q d) (i : Column G Q d) := p (some (some (.inl (.inl i))))
def number (p : Record G Q d) (i : Var V) :=
  if h : i ∈ vars G Q d then left p ⟨i,h⟩ - right p ⟨i,h⟩ else 0

def result (p : Record G Q d) := construct G (p none) (number p)

def bitsNeeded (G Q : Graph V) (d : ℕ) :=
  Short.LP.budget (Fintype.card (Column G Q d)) (Fintype.card (Index G Q d)) (ceiling G Q d)

def check (G Q : Graph V) (d : ℕ) (p : Record G Q d) :=
  decide (∀ i, p i ≤ 2^bitsNeeded G Q d) && (matrix G Q d).accept p

variable {p : Record G Q d}

theorem scale_eq (k : 0 < p none)
    (h : Valid G Q d (read (primal (decode p)))) (i : Var V) (m : i ∈ vars G Q d) :
    (number p i:ℚ) = (p none:ℚ)*read (primal (decode p)) i := by
  let j : Column G Q d := ⟨i,m⟩
  have g : (0:ℚ) < p none := by exact_mod_cast k
  have a := h.pos i m
  simp only [read,dite_eq_left m] at a ⊢
  have e : primal (decode p) j = ((left p j:ℚ)-right p j)/p none := by
    simp [primal,decode,left,right,sub_div]
  have r : (right p j:ℚ) ≤ left p j := by
    change 0 ≤ primal (decode p) j at a
    rw [e] at a
    rw [le_div_iff₀ g,zero_mul] at a
    exact sub_nonneg.mp a
  rw [number,dite_eq_left m,Nat.cast_sub (Nat.cast_le.mp r),e,mul_div_cancel₀ _ g.ne']

theorem optimum (h : (matrix G Q d).accept p = true) :
    (result p).Optimal G Q d ∧ (result p).cost G = p (some none) := by
  obtain ⟨g,e,w⟩ := Short.LP.sound (checked h)
  have k := (of_decide_eq_true h).1
  have t := own (primal (decode p))
  have u := (equivalence t).mp g
  obtain ⟨b,a⟩ := from_scale u k (scale_eq k u)
  rw [← price_eq t,e] at a
  refine ⟨optimal b a w,?_⟩
  have l : (0:ℚ) < p none := by exact_mod_cast k
  rw [cost,decode,mul_div_cancel₀ _ l.ne'] at a
  exact Nat.cast_injective (R := ℚ) a

theorem exact_iff (G Q : Graph V) (d : ℕ) :
    (∃ p, check G Q d p = true) ↔ Q.card ≤ 2*(Density.closePairs G Q d).card := by
  constructor
  · rintro ⟨p,u⟩
    rw [check,Bool.and_eq_true] at u
    exact Cert.can_flow.mp ⟨_,(optimum u.2).1.1⟩
  intro m
  obtain ⟨p,h,l⟩ := short (dimensions G Q d).2.2 ((possible G Q d).mpr m) nonnegative
  refine ⟨p,?_⟩
  rw [check,Bool.and_eq_true]
  exact ⟨decide_eq_true l,h⟩
end ReachabilityPreservers.Network.Layer
