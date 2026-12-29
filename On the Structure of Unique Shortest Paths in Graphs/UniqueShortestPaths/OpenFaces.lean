import UniqueShortestPaths.Positive
import UniqueShortestPaths.Directed
import UniqueShortestPaths.Extract

/-! Pages 7–8. A directed board can have unmatched ordinary colorful
sides. The colorful image still obstructs a positive realization. No
cap with zero endpoint arcs, nor symmetry of the open board, is used. -/
noncomputable section
namespace UniqueShortestPaths
open Finset Surface
open scoped Classical
variable {I U V E : Type*} {P Q : I → Path U}

structure OpenPair (P Q : I → Path U) where
  start : ∀ i, (P i).source = (Q i).source
  finish : ∀ i, (P i).target = (Q i).target
  matchSide : Side Q ↪ Side P
  same : ∀ s, label Q s = label P (matchSide s)

namespace OpenPair

/-- All colorful incidences enumerate the geometric edges. The gray
ones enumerate the interior edges, with the same induced arrows after
reversing the gray words. The closing sides agree. -/
theorem extract (a : Dart P ≃ E) (c : Dart Q ↪ E)
    (hc : ∀ i, a (.inl i) = c (.inl i))
    (ho : ∀ x y, a x = c y → ends P x = ends Q y) : Nonempty (OpenPair P Q) := by
  have ex (t : Side Q) : ∃ s : Side P, a (.inr s) = c (.inr t) := by
    obtain ⟨i|s,h⟩ := a.surjective (c (.inr t))
    · exact (Sum.inl_ne_inr (c.injective ((hc i).symm.trans h))).elim
    exact ⟨s,h⟩
  choose m hm using ex
  have hi : Function.Injective m := by
    intro s t h
    exact Sum.inr.inj (c.injective ((hm s).symm.trans (by rw [h,hm])))
  exact ⟨⟨fun i => congrArg Prod.snd (ho _ _ (hc i)),
    fun i => congrArg Prod.fst (ho _ _ (hc i)),⟨m,hi⟩,
    fun t => (ho _ _ (hm t)).symm⟩⟩

def ofClosed (b : Pairing P Q) : OpenPair P Q :=
  ⟨b.start,b.finish,b.swap.matchSide.toEmbedding,b.swap.same⟩

theorem transfer (b : OpenPair P Q) (f : U → V) {A : Set (Arc V)}
    (hw : ∀ i, ((P i).relabel f).Walk A) (i : I) : ((Q i).relabel f).Walk A := by
  rw [Path.walk_sides]
  intro x hx
  obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hx
  change Path.Allows A (Prod.map f f (label Q ⟨i,k⟩))
  rw [b.same]
  exact (Path.walk_sides A f _).mp (hw _) _ (List.get_mem _ _)

variable [Fintype V] [Fintype I]

theorem cheaper (b : OpenPair P Q) (f : U → V) (w : Vector V) (hw : 0 ≤ w) :
    ∑ i, ((Q i).relabel f).cost w ≤ ∑ i, ((P i).relabel f).cost w := by
  let g := fun x : U × U => edge (f x.1) (f x.2) ⬝ᵥ w
  have e : ∑ s : Side Q, g (label Q s) ≤ ∑ s : Side P, g (label P s) := by
    calc
      _ = ∑ s ∈ univ.image b.matchSide, g (label P s) := by
        rw [sum_image b.matchSide.injective.injOn]
        exact sum_congr rfl fun s _ => congrArg g (b.same s)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ =>
        dotProduct_nonneg_of_nonneg (edge_nonneg _ _) hw)
  rw [Fintype.sum_sigma,Fintype.sum_sigma] at e
  simp only [Path.cost_sides]
  exact e

theorem agree (b : OpenPair P Q) (f : U → V) {w : Vector V} (hw : 0 ≤ w)
    {A : Set (Arc V)} (h : Realizes (fun i => (P i).relabel f) A w) :
    ∀ i, (P i).relabel f = (Q i).relabel f := by
  have strict (i : I) (hn : (Q i).relabel f ≠ (P i).relabel f) :=
    (h i).2 _ (b.transfer f (fun j => (h j).1) i)
      (by simp [b.start]) (by simp [b.finish]) hn
  intro i
  by_contra hn
  apply (b.cheaper f w hw).not_gt
  refine sum_lt_sum (fun j _ => ?_) ⟨i,mem_univ i,strict i (Ne.symm hn)⟩
  by_cases e : (Q j).relabel f = (P j).relabel f
  · exact le_of_eq (congrArg (Path.cost w) e.symm)
  exact (strict j e).le

theorem colorful (b : OpenPair P Q) (f : U → V) {S : Set (Path V)}
    (hs : SetStrong S) (hd : imagePaths P f ≠ imagePaths Q f) :
    ¬ Subsystem S (imagePaths P f) := by
  intro h
  obtain ⟨w,hw,hr⟩ := corollary_1_14 ((strong_range _).mp (theorem_1_4 hs h))
  exact hd (congrArg Set.range (funext (b.agree f (fun e => (hw e).le) hr)))

end OpenPair
end UniqueShortestPaths
namespace UniqueShortestPaths

/-! The words are the three sectors of an annulus between triangles.
Cut a gray triangle off each quadrilateral by placing its third vertex
inside the sector near its initial radial edge. Only the incidence and
path assertions, not an embedding in the plane, are checked here. -/
namespace Annulus
abbrev J := Fin 3
abbrev Vertex := J × J

def P (i : J) : Path Vertex :=
  .step (i,0) (.step (i,1) (.step (i+1,1) (.step (i+1,2) (.last (i,2)))))
def Q (i : J) : Path Vertex :=
  .step (i,0) (.step (i,1) (.last (i,2)))

def inc (s : Side Q) : Side P :=
  if s.2.val = 0 then ⟨s.1,⟨0,by exact (by decide : 0 < 4)⟩⟩ else ⟨s.1-1,⟨2,by exact (by decide : 2 < 4)⟩⟩

theorem board : Nonempty (OpenPair P Q) := by
  have hi : ∀ a b : Side Q, inc a = inc b → a = b := by decide +kernel
  exact ⟨⟨fun _ => rfl,fun _ => rfl,⟨inc,fun _ _ => hi _ _⟩,
    show ∀ s, label Q s = label P (inc s) from by decide +kernel⟩⟩

theorem boundary (s : Side P) : (∃ t, inc t = s) ↔ s.2.val = 0 ∨ s.2.val = 2 := by
  revert s
  decide +kernel

theorem different : imagePaths P id ≠ imagePaths Q id := by
  intro h
  obtain ⟨j,hj⟩ := (show (P 0).relabel id ∈ imagePaths Q id by rw [← h]; exact ⟨0,rfl⟩)
  simp only [Path.relabel_id] at hj
  exact (by decide : ∀ i, Q i ≠ P 0) j hj

theorem belongs {i : J} {e : Arc Vertex} (h : 0 < (Q i).flow e) :
    e.val.1.1 = i ∧ e.val.2.1 = i := by
  by_cases h₀ : e.val = ((i,0),(i,1))
  · rw [h₀]; exact ⟨rfl,rfl⟩
  by_cases h₁ : e.val = ((i,1),(i,2))
  · rw [h₁]; exact ⟨rfl,rfl⟩
  simp [Q,Path.flow,Path.source,edge_apply,h₀,h₁] at h

theorem stays {p : Path Vertex} (h : p.Walk (used Q)) :
    p.Uses (Q p.source.1).flow := by
  induction p with
  | last => simp [Path.Uses,Path.flow]
  | step a p ih =>
    obtain ⟨⟨hn,⟨i,he⟩⟩,hp⟩ := (Path.walk_step _ _ _).mp h
    obtain ⟨ha,hb⟩ := belongs he
    change a.1 = i at ha
    change p.source.1 = i at hb
    intro e hh
    change 0 < (Q a.1).flow e
    rw [ha]
    by_cases h₀ : e.val = (a,p.source)
    · rw [show e = ⟨_,hn⟩ from Subtype.ext h₀]
      exact he
    rw [← hb]
    exact ih hp _ (by simpa [Path.flow,edge_apply,h₀] using hh)

theorem gray_strong : Strong Q := by
  have hs : ∀ i, (Q i).nodes.Nodup := by decide
  refine ⟨used Q,fun _ => 1,fun i => ⟨⟨Path.simple_proper (hs i),fun _ h => ⟨i,h⟩⟩,?_⟩⟩
  intro p hp he ht hn
  exact False.elim (hn (Path.eq_of_uses (hs i) hp.1 he ht (by
    have u := stays hp
    rw [he] at u
    exact u)))

end Annulus

end UniqueShortestPaths
