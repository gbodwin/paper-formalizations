import VFTEmulators.LegTable
namespace VFTEmulators.Finder
open Finset
open scoped ENNReal
noncomputable section
variable {V : Type} [DecidableEq V] {G H : Graph V} {F S : Finset V}
    {x y : V} {u t : ℕ}

def best (x : V) : Table V → Option (Entry V)
  | [] => none
  | p::ps =>
    let z := best x ps
    if p.2.1 = x then
      match z with
      | none => some p
      | some q => if p.1 ≤ q.1 then some p else some q
    else z

theorem best_ok (x : V) (T : Table V) :
    match best x T with
    | none => ∀ p ∈ T, p.2.1 ≠ x
    | some p => p ∈ T ∧ p.2.1 = x ∧ ∀ q ∈ T, q.2.1 = x → p.1 ≤ q.1 := by
  induction T with
  | nil => simp [best]
  | cons a l ih =>
    rw [best]
    cases eq : best x l with
    | none =>
      rw [eq] at ih
      simp only at ih
      split <;> simp only [List.mem_cons] <;> grind
    | some b =>
      rw [eq] at ih
      simp only at ih
      by_cases e : a.2.1 = x
      · simp only [e,ite_true]
        split <;> simp only [List.mem_cons] <;> grind
      simp only [e,ite_false,List.mem_cons]
      grind

variable [Fintype V]

def oracle (G H : Graph V) (x y : V) (t : ℕ) (F : Finset V) :=
  (best x (layers G H F y t)).map fun p => p.2.2

theorem found (h : oracle G H x y t F = some S) : shortest G H x y F t S := by
  obtain ⟨⟨i,a,R⟩,e,rfl⟩ := Option.map_eq_some_iff.mp h
  have b := best_ok x (layers G H F y t)
  rw [e] at b
  obtain ⟨m,ea,minimal⟩ := b
  change a = x at ea
  subst a
  obtain ⟨le,j,lj,p,fr⟩ := sound G H F y t _ m
  have l : j ≤ t := lj.trans le
  have d := leg_realize p fr
  obtain ⟨r,eq,lr,T,q,fq⟩ := short_expansion (d.trans (by exact_mod_cast l : (j:ENNReal) ≤ t))
  obtain ⟨Z,z⟩ := covers G H F y t x r T lr q fq
  have ji : j ≤ r := lj.trans (minimal _ z rfl)
  exact ⟨j,le_antisymm d (eq.symm ▸ (by exact_mod_cast ji : (j:ENNReal) ≤ r)),l,p,fr⟩

theorem miss (h : oracle G H x y t F = none) : ¬cost G H unitW F x y ≤ t := by
  intro close
  obtain ⟨j,_,le,S,p,fr⟩ := short_expansion close
  obtain ⟨Z,z⟩ := covers G H F y t x j S le p fr
  have b := best_ok x (layers G H F y t)
  rw [Option.map_eq_none_iff.mp h] at b
  exact b _ z rfl
end
end VFTEmulators.Finder
