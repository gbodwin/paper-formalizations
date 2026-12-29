import VFTEmulators.FirstQuota
namespace VFTEmulators.Chrono
open Finset VFTEmulators.Inter
open scoped Classical
noncomputable section
variable {V B : Type} [DecidableEq V] [DecidableEq B] {S : Graph V} {k : ℕ}
  (D : View B S k) (τ : ℕ)

abbrev Family (V B : Type) := V × V → Finset (Word B)
abbrev Shorter (V B : Type) (j : ℕ) := ∀ i, i < j+1 → Family V B

def time (p : Word B) := p.toFinset.sup D.rank

def splice {j : ℕ} (A : Shorter V B j) (uv : V × V) (e : Sym2 B) (i : Fin (j+1)) (z : Bool) :=
  let u := D.π (directed e z).1
  let v := D.π (directed e z).2
  let left := A (j-i.val) (by omega) (uv.1,u)
  let right := A i.val i.isLt (v,uv.2)
  if j = 0 ∨ i.val%2 = 1 then
    (left ×ˢ right).image (fun t => t.1 ++ e :: t.2)
  else ∅

def atEdge {j : ℕ} (A : Shorter V B j) (uv : V × V) (e : Sym2 B) :=
  ((univ : Finset (Fin (j+1))).biUnion fun i => univ.biUnion (splice D A uv e i)).filter
    fun p => SALA D.G D.π D.rank D.F (j+1) p ∧ endsAt D.G D.π p uv ∧ Top D p e

def candidates {j : ℕ} (A : Shorter V B j) (uv : V × V) :=
  D.G.biUnion (atEdge D A uv)

def chosen : (j : ℕ) → Family V B
  | 0 => fun uv => if uv.1 = uv.2 then {[]} else ∅
  | j+1 => fun uv =>
    first (candidates D (j := j) (fun i _ => chosen i) uv) (time D) (τ^((j+1)/2))
termination_by j => j

def pool (j : ℕ) (uv : V × V) :=
  candidates D (j := j) (fun i _ => chosen D τ i) uv

theorem chosen_eq (j : ℕ) (uv : V × V) :
    chosen D τ (j+1) uv = first (pool D τ j uv) (time D) (τ^((j+1)/2)) := by
  rw [chosen];rfl

theorem quota (j : ℕ) (uv : V × V) : (chosen D τ j uv).card ≤ τ^(j/2) := by
  cases j with
  | zero => rw [chosen];dsimp only;split <;> simp
  | succ j => rw [chosen_eq];exact first_le .. 

omit [DecidableEq V] in
theorem stamp {p : Word B} {e : Sym2 B} (h : Top D p e) : time D p = D.rank e := by
  exact le_antisymm (Finset.sup_le (fun a ha => h.2 a (List.mem_toFinset.mp ha)))
    (Finset.le_sup (f := D.rank) (List.mem_toFinset.mpr h.1))

omit [DecidableEq V] [DecidableEq B] in
theorem unique {e a : Sym2 B} (he : e ∈ D.G) (ha : a ∈ D.G) (eq : D.rank a = D.rank e) :
    a = e := D.inj ha he eq

theorem now {e : Sym2 B} {j : ℕ} (he : e ∈ D.G) (uv : V × V) :
    ((pool D τ j uv).filter fun p => time D p = D.rank e) =
    atEdge D (j := j) (fun i _ => chosen D τ i) uv e := by
  ext p
  constructor
  · intro hp
    obtain ⟨m,eq⟩ := mem_filter.mp hp
    obtain ⟨a,ha,g⟩ := mem_biUnion.mp m
    have t := (mem_filter.mp g).2.2.2
    rw [stamp D t] at eq
    rwa [← unique D he ha eq]
  intro h
  exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨_,he,h⟩,stamp D (mem_filter.mp h).2.2.2⟩
end
end VFTEmulators.Chrono
