import UniqueShortestPaths.Word

/-! Path families from cyclic words and matching of geometric edges. -/
noncomputable section
namespace UniqueShortestPaths.Surface
open Set Topology Pairing Polar
open scoped Classical
variable {V E J X : Type*} [TopologicalSpace X]
  {s : Skeleton V E X} {F G : J → C(Disk,X)} {P Q : J → Path V} {c : J → E}
  {u v : J → Bool}

structure Words (s : Skeleton V E X) (F : J → C(Disk,X)) (c : J → E)
    (u : J → Bool) (P : J → Path V) where
  round : ∀ i, Round s F i
  word : ∀ i, (round i).Word (u i) (c i) (P i)

theorem words_exist (r : ∀ i, Round s F i)
    (hc : ∀ i, ∃ z, F i z ∈ s.edge (c i) '' innerSeg) (u : J → Bool) :
    ∃ P, Nonempty (Words s F c u P) := by
  choose p h using fun i => (r i).exists_word (u i) ⟨c i,hc i⟩
  exact ⟨p,⟨⟨r,fun i => Classical.choice (h i)⟩⟩⟩

namespace Words
variable (w : Words s F c u P)

def positions : Dart P ≃ (Σ i, OnFace s F i) :=
  (foot P).trans (Equiv.sigmaCongrRight fun i => (w.word i).order)

def name (d : Dart P) : E := (w.positions d).2.val

theorem close (i : J) : w.name (.inl i) = c i := by
  have eq : w.positions (.inl i) = ⟨i,(w.word i).order (Fin.last _)⟩ := by
    unfold positions
    rw [Equiv.trans_apply,foot_close]
    rfl
  unfold name
  rw [eq]
  exact (w.word i).anchor

theorem endpoints (d : Dart P) :
    ends P d = ((w.round (w.positions d).1).start (u (w.positions d).1) (w.positions d).2,
                (w.round (w.positions d).1).finish (u (w.positions d).1) (w.positions d).2) := by
  cases d with
  | inl i =>
    simp only [positions,Equiv.trans_apply,foot_close]
    exact (w.word i).last
  | inr d =>
    have eq : w.positions (.inr d) = ⟨d.1,(w.word d.1).order d.2.castSucc⟩ := by
      unfold positions
      rw [Equiv.trans_apply,foot_ordinary]
      rfl
    rw [eq]
    exact (w.word d.1).edge d.2

theorem bijective (h : Attached s F) [Finite J] [T2Space X] : Function.Bijective w.name := by
  let _ : TopologicalSpace J := ⊥
  let _ : DiscreteTopology J := ⟨rfl⟩
  let proj (x : Σ i, OnFace s F i) := x.2.val
  have bij : Function.Bijective proj := by
    constructor
    · rintro ⟨i,⟨e,he⟩⟩ ⟨j,⟨a,ha⟩⟩ eq
      change e = a at eq
      subst a
      have eq := (h.interiors.unique_face (s := s) e (h.side e)).unique he ha
      subst j
      rfl
    intro e
    obtain ⟨i,hi,_⟩ := h.interiors.unique_face (s := s) e (h.side e)
    exact ⟨⟨i,⟨e,hi⟩⟩,rfl⟩
  exact bij.comp w.positions.bijective

variable (z : Words s G c v Q)

theorem closing (i : J) : w.name (.inl i) = z.name (.inl i) :=
  (w.close i).trans (z.close i).symm

theorem matchOrdinary [Finite J] [T2Space X] (hf : Attached s F) (hg : Attached s G) :
    ∃ m : Side P ≃ Side Q, ∀ d, w.name (.inr d) = z.name (.inr (m d)) := by
  have hl := w.bijective hf
  have hr := z.bijective hg
  have ex (d : Side P) : ∃ t : Side Q, w.name (.inr d) = z.name (.inr t) := by
    obtain ⟨i|t,h⟩ := hr.2 (w.name (.inr d))
    · exact (Sum.inl_ne_inr (hl.1 ((w.closing z i).trans h))).elim
    exact ⟨t,h.symm⟩
  choose m hm using ex
  have hi : Function.Injective m := by
    intro a b he
    exact Sum.inr.inj (hl.1 ((hm a).trans (he.symm ▸ (hm b).symm)))
  have hs : Function.Surjective m := by
    intro t
    obtain ⟨i|d,h⟩ := hl.2 (z.name (.inr t))
    · exact (Sum.inl_ne_inr (hr.1 ((w.closing z i).symm.trans h))).elim
    exact ⟨d,Sum.inr.inj (hr.1 ((hm d).symm.trans h))⟩
  exact ⟨Equiv.ofBijective m ⟨hi,hs⟩,hm⟩

theorem label (d : Dart P) :
    let b := (w.round (w.positions d).1).direction (u (w.positions d).1) (w.positions d).2
    ends P d = (s.pole (w.name d) b,s.pole (w.name d) (!b)) := w.endpoints d

theorem unordered (d : Dart P) (e : Dart Q) (h : w.name d = z.name e) :
    Unordered (ends P d) (ends Q e) := by
  rw [w.label,z.label,h]
  generalize (w.round _).direction _ _ = a
  generalize (z.round _).direction _ _ = b
  cases a <;> cases b <;> simp [Unordered]

theorem ordered (hf : Attached s F) (hg : Attached s G) (hd : Disjoint (patch F) (patch G))
    (ha : Aligned F G) (hu : ∀ i, u i = false) (hv : ∀ i, v i = true)
    (d : Dart P) (e : Dart Q) (h : w.name d = z.name e) :
    ends P d = ends Q e := by
  have he := round_sign hf hg hd ha (w.round _) (z.round _) (w.positions d).2 (z.positions e).2 h
  rw [w.label,z.label,h]
  simp [Round.direction,hu,hv,he]

end Words

namespace Decomposition
variable (d : Decomposition J V E X)

theorem read (u v : J → Bool) :
    ∃ P Q, Nonempty (Words d.s d.F d.close u P) ∧ Nonempty (Words d.s d.G d.close v Q) := by
  obtain ⟨r,t,_⟩ := d.extract
  obtain ⟨P,hP⟩ := words_exist r d.colorful u
  obtain ⟨Q,hQ⟩ := words_exist t d.gray v
  exact ⟨P,Q,hP,hQ⟩

def Directed (P Q : J → Path V) :=
  Aligned d.F d.G ∧ Nonempty (Words d.s d.F d.close (fun _ => false) P) ∧
    Nonempty (Words d.s d.G d.close (fun _ => true) Q)

def Unoriented (P Q : J → Path V) :=
  ∃ u v, Nonempty (Words d.s d.F d.close u P) ∧ Nonempty (Words d.s d.G d.close v Q)

theorem matching (h : d.Directed P Q) : Nonempty (Pairing P Q) := by
  let _ := d.hausdorff
  let _ := d.finite.1
  obtain ⟨ha,⟨w⟩,⟨z⟩⟩ := h
  obtain ⟨m,hm⟩ := w.matchOrdinary z d.left d.right
  have he := w.ordered z d.left d.right d.disjoint ha (fun _ => rfl) (fun _ => rfl)
  exact ⟨⟨fun i => (Prod.mk.inj (he _ _ (w.closing z i))).2,
    fun i => (Prod.mk.inj (he _ _ (w.closing z i))).1,m,fun a => he _ _ (hm a)⟩⟩

theorem matchingU (h : d.Unoriented P Q) : Nonempty (UPairing P Q) := by
  let _ := d.hausdorff
  let _ := d.finite.1
  obtain ⟨_,_,⟨w⟩,⟨z⟩⟩ := h
  obtain ⟨m,hm⟩ := w.matchOrdinary z d.left d.right
  refine ⟨⟨fun i => ?_,m,fun a => w.unordered z _ _ (hm a)⟩⟩
  rcases w.unordered z _ _ (w.closing z i) with he|he
  · exact .inl (congrArg Prod.swap he)
  exact .inr (congrArg Prod.swap he)

variable {W : Type*} [Fintype W] {S : Set (Path W)}

theorem obstruction [Fintype V] (h : d.Directed P Q) (hd : range P ≠ range Q)
    {T : Set (Path V)} (hs : Subsystem T (range P) ∨ Subsystem T (range Q)) : ¬ SetStrong T := by
  let _ := d.finite.1
  let _ := Fintype.ofFinite J
  exact theorem_1_8 (d.matching h).some hd hs

theorem directed (h : d.Directed P Q) (f : V → W) (hs : SetStrong S)
    (hd : imagePaths P f ≠ imagePaths Q f) :
    ¬ Subsystem S (imagePaths P f) ∧ ¬ Subsystem S (imagePaths Q f) := by
  let _ := d.finite.1
  let _ := Fintype.ofFinite J
  exact forward_1_10 (d.matching h).some f hs hd

theorem undirected (h : d.Unoriented P Q) (f : V → W) (hs : SetStrong (saturate S))
    (hd : saturate (imagePaths P f) ≠ saturate (imagePaths Q f)) :
    ¬ USubsystem S (imagePaths P f) ∧ ¬ USubsystem S (imagePaths Q f) := by
  let _ := d.finite.1
  let _ := Fintype.ofFinite J
  exact forward_1_13 (d.matchingU h).some f hs hd

end Decomposition
end UniqueShortestPaths.Surface
end
