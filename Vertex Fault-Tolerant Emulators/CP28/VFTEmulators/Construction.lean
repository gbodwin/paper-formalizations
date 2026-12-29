import VFTEmulators.Sampling
import VFTEmulators.Detour

namespace VFTEmulators
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {f d b r : ℕ}
  {x y : V} {G : Graph V}

def nbr (G : Graph V) (x : V) : Finset V :=
  univ.filter fun y => x ≠ y ∧ s(x,y) ∈ G

@[simp] theorem mem_nbr : y ∈ nbr G x ↔ Adj G x y := by simp [nbr, Adj]

def pick (G : Graph V) (d : ℕ) (x : V) : Finset V :=
  (exists_subset_card_eq (min_le_right d (nbr G x).card)).choose

theorem picked (G : Graph V) (d : ℕ) (x : V) :
    pick G d x ⊆ nbr G x ∧ (pick G d x).card = min d (nbr G x).card :=
  (exists_subset_card_eq (min_le_right d (nbr G x).card)).choose_spec

def dense (G : Graph V) (d : ℕ) (x : V) := d < (nbr G x).card

def base (G : Graph V) (d : ℕ) : Graph V :=
  univ.biUnion fun x => (pick G d x).image fun y => s(x,y)

def sampled (w : Tape (V × V) b r) : Graph V :=
  (univ.filter fun i => (w i).1 ≠ (w i).2).image fun i => s((w i).1,(w i).2)

def output (G : Graph V) (d : ℕ) (w : Tape (V × V) b r) : Graph V :=
  base G d ∪ sampled w

theorem output_size (G : Graph V) (d : ℕ) (w : Tape (V × V) b r) :
    (output G d w).card ≤ Fintype.card V * d + b*r := by
  apply (card_union_le ..).trans
  apply Nat.add_le_add
  · unfold base
    apply card_biUnion_le.trans
    have h := sum_le_card_nsmul (univ : Finset V)
      (fun x => ((pick G d x).image fun y => s(x,y)).card) d (fun x _ =>
      card_image_le.trans ((picked G d x).2.le.trans (min_le_left ..)))
    rw [card_univ] at h
    exact h
  · unfold sampled
    exact card_image_le.trans ((card_filter_le _ _).trans (by simp))

theorem retain (w : Tape (V × V) b r) (h : y ∈ pick G d x) :
    Adj G x y ∧ Adj (output G d w) x y := by
  have g := mem_nbr.mp ((picked G d x).1 h)
  exact ⟨g, g.1, mem_union.mpr (.inl (mem_biUnion.mpr
    ⟨x,mem_univ _,mem_image.mpr ⟨y,h,rfl⟩⟩))⟩

theorem light_all (w : Tape (V × V) b r) (h : Adj G x y) (l : ¬dense G d x) :
    Adj (output G d w) x y := by
  have a := picked G d x
  have eq := eq_of_subset_of_card_le a.1 (a.2.symm ▸
    (min_eq_right (le_of_not_gt l)).ge)
  apply (retain w _).2
  rw [eq]
  exact mem_nbr.mpr h

theorem take_link (G : Graph V) (d : ℕ) (w : Tape (V × V) b r) (i : Fin (b*r)) :
    (w i).1 = (w i).2 ∨ Adj (output G d w) (w i).1 (w i).2 := by
  by_cases h : (w i).1 = (w i).2
  · exact .inl h
  exact .inr ⟨h, mem_union.mpr (.inr (mem_image.mpr
    ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩))⟩

/-- A padded enumeration allows even the empty fault set, including when f=n. -/
def decode (c : Fin f → Option V) : Finset V :=
  univ.filter fun x => ∃ i, c i = some x

theorem encodable (F : Finset V) (h : F.card ≤ f) : ∃ c : Fin f → Option V, decode c = F := by
  let e := Fintype.equivFin ↥F
  have he : Fintype.card ↥F ≤ f := by simpa using h
  let c : Fin f → Option V := fun i =>
    if p : i.val < Fintype.card ↥F then some (e.symm ⟨i.val,p⟩).val else none
  refine ⟨c, ?_⟩
  ext x
  simp only [decode,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨i,hi⟩
    unfold c at hi
    split at hi
    · exact (Option.some.inj hi) ▸ (e.symm _).property
    · contradiction
  · intro hx
    let j := e ⟨x,hx⟩
    refine ⟨⟨j.val,lt_of_lt_of_le j.isLt he⟩, ?_⟩
    dsimp only [c]
    rw [dite_eq_left j.isLt]
    simp [j]

abbrev Index (V : Type*) (f : ℕ) := (Fin f → Option V) × V × V

theorem index_card (V : Type*) [Fintype V] (f : ℕ) :
    Fintype.card (Index V f) ≤ (Fintype.card V + 1)^(f+2) := by
  simp only [Index,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_option,
    pow_add,pow_two]
  gcongr <;> omega

def targets (G : Graph V) (d : ℕ) (four : Bool) (i : Index V f) : Finset (V × V) :=
  (pick G d i.2.1 \ decode i.1) ×ˢ
    (if four then pick G d i.2.2 \ decode i.1 else {i.2.2})

def power (four : Bool) : ℕ := if four then 3 else 2
def slack (four : Bool) : ℕ := if four then 4 else 2

theorem target_size {s : ℕ} (four : Bool) (c : Fin f → Option V)
    (hc : (decode c).card ≤ f)
    (hx : dense G (s+f) x) (hy : dense G (s+f) y) :
    s^(power four - 1) ≤ (targets G (s+f) four (c,x,y)).card := by
  have remain : ∀ z, dense G (s+f) z → s ≤ (pick G (s+f) z \ decode c).card := by
    intro z hz
    apply le_trans _ (le_card_sdiff _ _)
    rw [(picked ..).2, min_eq_left (le_of_lt hz)]
    omega
  cases four
  · simpa [targets,power] using remain x hx
  · simpa [targets,power,pow_two] using Nat.mul_le_mul (remain x hx) (remain y hy)

end
end VFTEmulators
