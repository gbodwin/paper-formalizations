import Weak.Sparse
namespace Directed.LDD
open Finset Poly Height Maker
variable {E : Type} [Fintype E] [LinearOrder E] {A : Finset E → Prop}
    [Fintype (Subtype A)] {b : E → ℚ}

@[instance_reducible] def sortCuts (A : Finset E → Prop) : LinearOrder (Subtype A) :=
  LinearOrder.lift' (fun X => arrange X.val) (by
    intro X Y h
    exact Subtype.ext ((arrangement X.val).2.1.symm.trans
      ((congrArg List.toFinset h).trans (arrangement Y.val).2.1)))

attribute [local instance] sortCuts

def active (p : Subtype A → ℚ) := univ.filter fun i => p i ≠ 0
def options (A : Finset E → Prop) [Fintype (Subtype A)] (b : E → ℚ) (k : ℕ) :=
  (Rational.vectors (Subtype A) k).filter fun p =>
    (∑ i, p i) = 1 ∧ (∀ e, (∑ i, if e ∈ i.val then p i else 0) ≤ b e) ∧
    (active p).card ≤ Fintype.card E + 2

theorem limitSearch (h : Bound A b) (hb : ∀ e, 0 ≤ b e) {m : ℕ} (hi : ∀ e, Small m (b e)) :
    (options A b (2^radius (Fintype.card E+3) m)).Nonempty := by
  obtain ⟨p,t,c,s⟩ := sparse h hb hi
  exact ⟨p,mem_filter.mpr ⟨Fintype.mem_piFinset.mpr c.grid,t.total,t.cap,s⟩⟩

theorem found (h : Bound A b) (hb : ∀ e, 0 ≤ b e) :
    ∃ k, (options A b k).Nonempty :=
  ⟨_,limitSearch h hb (m:=univ.sup (fun e => bits (b e)))
    (fun e => (input _).mono (le_sup (f:=fun i => bits (b i)) (mem_univ e)))⟩

def first (h : Bound A b) (hb : ∀ e, 0 ≤ b e) := Nat.find (found h hb)

def distribution (h : Bound A b) (hb : ∀ e, 0 ≤ b e) :=
  select _ (Nat.find_spec (found h hb))

theorem distribution_spec (h : Bound A b) (hb : ∀ e, 0 ≤ b e) :
    let p := distribution h hb
    Mix A b (Subtype A) Subtype.val p ∧ (active p).card ≤ Fintype.card E + 2 ∧
    ∀ m, (∀ e, Small m (b e)) → first h hb ≤ 2^radius (Fintype.card E+3) m := by
  obtain ⟨k,t,z,s⟩ := mem_filter.mp (selected _ (Nat.find_spec (found h hb)))
  exact ⟨⟨fun i => i.property,Rational.vectors_nonnegative k,t,z⟩,s,
    fun _ f => Nat.find_min' _ (limitSearch h hb f)⟩
end Directed.LDD
