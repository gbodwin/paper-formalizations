import Words
set_option autoImplicit false
namespace Bridge.Clean
variable {Q W : Type} {E : Edge Q W} {K : Q → W → Prop} {r : Q}
  {m : Nat} {v : Nat → W} {e : Nat → Q}

theorem projectWitness (z : Witness (restrict E K) All r m v e) :
    Witness E All r m v e :=
  ⟨⟨z.pos,z.river.1,fun i hi => (z.step i hi).1,z.prior,z.diff⟩,z.nodes,z.paths⟩

namespace Layers
variable {w k : Nat} {u t : List Nat} {s : Rows P V}

theorem uniqueRoute (hk : 2 ≤ k) (h : u ∈ words w (k-1)) (g : t ∈ words w (k-1))
    (a : s.Sublist (slice w k u)) (b : s.Sublist (slice w k t))
    (badS : ¬ unbridged (net w k) (labs w).length s) : u = t := by
  have h₁ := (info h).1
  have h₂ := (info g).1
  apply Classical.byContradiction
  intro diff
  apply badS
  intro r m v e _ z
  obtain ⟨_,len,coord⟩ := shape hk (projectWitness z)
  apply diff
  apply List.ext_getElem (by omega)
  intro i x y
  have hi : i+1 < m := by omega
  have same : vertex u (i+1) = vertex t (i+1) := by
    have mem := (z.step (i+1) hi).2.1
    have f : (e (i+1)).1 = vertex u (e (i+1)).1.1 := (sel.mp (a.subset mem)).2.1
    have l : (e (i+1)).1 = vertex t (e (i+1)).1.1 := (sel.mp (b.subset mem)).2.1
    have eq := f.symm.trans l
    rw [← (z.step (i+1) hi).1.2.2.1,coord _ (by omega)] at eq
    exact eq
  rw [← readAt x,← readAt y,same]

noncomputable def tally (w k : Nat) :=
  (catalog (rows w k) (unbridged (net w k) (labs w).length)).length

theorem many (hk : 2 ≤ k) (hw : k < w) : w^(k-1) ≤ tally w k := by
  classical
  let good := unbridged (net w k) (labs w).length
  have choose : ∀ u ∈ words w (k-1), ∃ a, a.Sublist (slice w k u) ∧ critical good a :=
    fun _ h => criticalBelow (bad hk hw h)
  let f := fun u => if h : u ∈ words w (k-1) then Classical.choose (choose u h) else []
  have spec : ∀ u ∈ words w (k-1), (f u).Sublist (slice w k u) ∧ critical good (f u) := by
    intro u h
    simp only [f,dite_eq_left h]
    exact Classical.choose_spec (choose u h)
  rw [← num]
  apply cardMap (f := f) (distinct _ _)
  · intro u h
    exact sel.mpr ⟨enumAll ((spec u h).1.trans sub),(spec u h).2⟩
  intro u h t g eq
  exact uniqueRoute hk h g (spec u h).1 (eq.symm ▸ (spec t g).1) (spec u h).2.1

def keep (k : Nat) (p : P) (x : V) := ¬ (p = jump k ∧ x = (0,0))

theorem cut (w : Nat) (hk : 2 ≤ k) :
    (∀ j, Free (restrict (net w k) (keep k)) All j) ∧
      (rows w k).length ≤ (retained (rows w k) (keep k)).length+1 := by
  constructor
  · intro j r m v e _ z
    have eq := (shape hk (projectWitness z)).1
    subst r
    exact z.river.2.1 ⟨rfl,z.river.1.2.2.1⟩
  let f := fun z : P × V => keep k z.1 z.2
  have small : count (rows w k) (fun x => ¬ f x) ≤ [(jump k,(0,0))].length := by
    apply List.Nodup.length_le_of_subset (sub.nodup (valid w (by omega : 0 < k)).nd)
    intro x h
    have eq : x.1 = jump k ∧ x.2 = (0,0) := Classical.byContradiction (sel.mp h).2
    exact List.mem_singleton.mpr (Prod.ext eq.1 eq.2)
  change count _ _ ≤ 1 at small
  change _ ≤ count _ f + 1
  have := part (rows w k) f
  omega
end Layers
end Bridge.Clean
