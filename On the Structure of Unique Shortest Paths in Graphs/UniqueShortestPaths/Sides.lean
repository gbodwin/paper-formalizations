import UniqueShortestPaths.Reversal

/-! §§1.6–1.10 and 4.1. The closing sides of polygons are paired by
the perfect matching. Index the two colors by these pairs of faces.
Remaining sides are *positions*, even when endpoint labels coincide. -/
noncomputable section
namespace UniqueShortestPaths
open Finset
open scoped Classical
variable {U V I : Type*}
namespace Path

def relabel (f : U → V) : Path U → Path V
  | last a => last (f a)
  | step a p => step (f a) (p.relabel f)

@[simp] theorem relabel_source (f : U → V) (p : Path U) :
    (p.relabel f).source = f p.source := by cases p <;> rfl
@[simp] theorem relabel_target (f : U → V) (p : Path U) :
    (p.relabel f).target = f p.target := by induction p <;> simp_all [relabel,target]
@[simp] theorem relabel_nodes (f : U → V) (p : Path U) :
    (p.relabel f).nodes = p.nodes.map f := by induction p <;> simp_all [relabel,nodes]
@[simp] theorem relabel_id (p : Path U) : p.relabel id = p := nodes_inj (by simp)

def sides : Path V → List (V × V)
  | last _ => []
  | step a p => (a,p.source) :: p.sides

def Allows (E : Set (Arc V)) (x : V × V) : Prop := ∃ h, (⟨x,h⟩ : Arc V) ∈ E

theorem walk_step (E : Set (Arc V)) (a : V) (p : Path V) :
    (step a p).Walk E ↔ Allows E (a,p.source) ∧ p.Walk E := by
  constructor
  · intro h
    exact ⟨⟨h.1.1,h.2 _ (flow_head h.1.1)⟩,h.1.2,fun e he =>
      h.2 e (add_pos_of_nonneg_of_pos (edge_nonneg _ _ e) he)⟩
  · rintro ⟨⟨hn,ha⟩,hp⟩
    refine ⟨⟨hn,hp.1⟩,fun e he => ?_⟩
    by_cases h : e.val = (a,p.source)
    · exact (Subtype.ext h : e = ⟨_,hn⟩).symm ▸ ha
    exact hp.2 e (by simpa [flow,edge_apply,h] using he)

theorem walk_sides (E : Set (Arc V)) (f : U → V) (p : Path U) :
    (p.relabel f).Walk E ↔ ∀ x ∈ p.sides, Allows E (Prod.map f f x) := by
  induction p with
  | last => simp [Walk,relabel,Proper,sides,flow]
  | step a p ih => simp [relabel,sides,walk_step,ih]

theorem sum_get {A M : Type*} [AddCommMonoid M] (l : List A) (g : A → M) :
    ∑ k, g (l.get k) = (l.map g).sum := by
  rw [← List.sum_ofFn, ← Function.comp_def, ← List.map_ofFn, List.ofFn_get]

theorem cost_sides [Fintype V] (w : Vector V) (f : U → V) (p : Path U) :
    (p.relabel f).cost w =
      ∑ k, edge (f (p.sides.get k).1) (f (p.sides.get k).2) ⬝ᵥ w := by
  rw [sum_get _ (fun x : U × U => edge (f x.1) (f x.2) ⬝ᵥ w)]
  induction p <;> simp_all [relabel,sides,cost]

end Path

abbrev Side (P : I → Path U) := Σ i, Fin (P i).sides.length
def label (P : I → Path U) (s : Side P) := (P s.1).sides.get s.2

/-- Oriented incidence record. Read gray boundaries backwards. A closing
side goes from target to source. No minimum length or injectivity. -/
structure Pairing (P Q : I → Path U) where
  start : ∀ i, (P i).source = (Q i).source
  finish : ∀ i, (P i).target = (Q i).target
  matchSide : Side P ≃ Side Q
  same : ∀ s, label P s = label Q (matchSide s)

def imagePaths (P : I → Path U) (f : U → V) : Set (Path V) :=
  Set.range fun i => (P i).relabel f

namespace Pairing
variable {P Q : I → Path U}

def swap (b : Pairing P Q) : Pairing Q P where
  start i := (b.start i).symm
  finish i := (b.finish i).symm
  matchSide := b.matchSide.symm
  same s := by simpa using (b.same (b.matchSide.symm s)).symm

theorem transfer (b : Pairing P Q) (f : U → V) {E : Set (Arc V)}
    (hw : ∀ i, ((P i).relabel f).Walk E) (i : I) : ((Q i).relabel f).Walk E := by
  rw [Path.walk_sides]
  intro x hx
  obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hx
  change Path.Allows E (Prod.map f f (label Q ⟨i,k⟩))
  rw [b.swap.same]
  exact (Path.walk_sides E f _).mp (hw _) _ (List.get_mem _ _)

variable [Fintype V] [Fintype I]

theorem cost_eq (b : Pairing P Q) (f : U → V) (w : Vector V) :
    ∑ i, ((P i).relabel f).cost w = ∑ i, ((Q i).relabel f).cost w := by
  let g := fun x : U × U => edge (f x.1) (f x.2) ⬝ᵥ w
  have e := Fintype.sum_equiv b.matchSide (fun s => g (label P s))
    (fun s => g (label Q s)) (fun s => congrArg g (b.same s))
  rw [Fintype.sum_sigma,Fintype.sum_sigma] at e
  simp only [Path.cost_sides]
  exact e

/-- The forward obstruction, before reducing either side. Even the matched
face lists agree term by term. Thus taking set images is sound. -/
theorem coincide (b : Pairing P Q) (f : U → V)
    (h : Strong (fun i => (P i).relabel f)) :
    ∀ i, (P i).relabel f = (Q i).relabel f := by
  obtain ⟨E,w,hw⟩ := h
  have strict (i : I) (hn : (Q i).relabel f ≠ (P i).relabel f) :=
    (hw i).2 _ (b.transfer f (fun j => (hw j).1) i)
      (by simp [b.start]) (by simp [b.finish]) hn
  have le (i : I) (_ : i ∈ univ) :
      ((P i).relabel f).cost w ≤ ((Q i).relabel f).cost w := by
    by_cases e : (Q i).relabel f = (P i).relabel f
    · exact le_of_eq (congrArg (Path.cost w) e.symm)
    exact (strict i e).le
  intro i
  by_contra hn
  exact (strict i (Ne.symm hn)).ne ((sum_eq_sum_iff_of_le le).mp (b.cost_eq f w) i (mem_univ _))

theorem obstruction (b : Pairing P Q) (f : U → V)
    (hne : imagePaths P f ≠ imagePaths Q f) : ¬ Strong (fun i => (P i).relabel f) :=
  fun h => hne (congrArg Set.range (funext (b.coincide f h)))

end Pairing
end UniqueShortestPaths
