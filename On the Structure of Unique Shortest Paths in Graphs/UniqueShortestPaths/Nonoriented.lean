import UniqueShortestPaths.Unordered

/-! Unordered forward obstruction for arbitrary edge identifications.
For the converse an orientable witness suffices, since every right
image is excluded from the prescribed family in *both* directions. -/
noncomputable section
namespace UniqueShortestPaths
open scoped Classical
universe u v w
variable {I : Type u} {V : Type v} {U : Type w}

def Pairing.forget {P Q : I → Path U} (b : Pairing P Q) : UPairing P Q :=
  ⟨fun i => .inl (Prod.ext (b.start i) (b.finish i)),b.matchSide,fun s => .inl (b.same s)⟩

theorem saturate_map {P Q : I → Path U} (f : U → V)
    (h : saturate (Set.range P) = saturate (Set.range Q)) :
    saturate (imagePaths P f) = saturate (imagePaths Q f) := by
  have e (p : Path U) : (p.reverse.relabel f) = (p.relabel f).reverse :=
    Path.nodes_inj (by simp)
  have he (R : I → Path U) :
      saturate (imagePaths R f) = (fun p => p.relabel f) '' saturate (Set.range R) := by
    rw [imagePaths,saturate_range,saturate_range,← Set.range_comp]
    apply congrArg Set.range
    funext x
    rcases x with ⟨_|_,i⟩
    · rfl
    exact (e (R i)).symm
  rw [he,he,h]

variable [Fintype V]

theorem u_range (P : I → Path V) :
    SetStrong (saturate (Set.range P)) ↔ UndirectedStrong P := by
  rw [saturate_range,strong_range,corollary_1_15]

variable [Fintype I]

theorem forward_1_13 {P Q : I → Path U} (b : UPairing P Q) (f : U → V)
    {S : Set (Path V)} (hs : SetStrong (saturate S))
    (hd : saturate (imagePaths P f) ≠ saturate (imagePaths Q f)) :
    ¬ USubsystem S (imagePaths P f) ∧ ¬ USubsystem S (imagePaths Q f) :=
  ⟨fun h => hd (b.coincide f ((u_range _).mp (u_inherit hs h))),
    fun h => hd (b.swap.coincide f ((u_range _).mp (u_inherit hs h))).symm⟩

theorem reverse_1_13 {P : I → Path V} (hs : ∀ i, (P i).Simple) (hc : Consistent (both P))
    (hn : ¬ UndirectedStrong P) :
    ∃ (g : Gluing.{max u v,v} V) (f : g.Vertices → V),
      saturate (Set.range g.colorful) ≠ saturate (Set.range g.gray) ∧
      saturate (imagePaths g.colorful f) ≠ saturate (imagePaths g.gray f) ∧
      imagePaths g.colorful f ⊆ saturate (Set.range P) := by
  have hbs : ∀ i, (both P i).Simple := by
    rintro ⟨_|_,i⟩
    · exact hs i
    exact (Path.simple_reverse _).mpr (hs i)
  obtain ⟨g,hp,hq⟩ := sew_witness hbs hc (mt (corollary_1_15 P).mpr hn)
  rw [← saturate_range] at hp hq
  have hd : saturate (imagePaths g.colorful g.pairing.project) ≠
      saturate (imagePaths g.gray g.pairing.project) := by
    rw [g.images.1,g.images.2]
    intro he
    obtain ⟨i⟩ := g.inhabited
    have hm : g.Q i ∈ saturate (Set.range g.P) :=
      he.symm ▸ (show g.Q i ∈ saturate (Set.range g.Q) from .inl ⟨i,rfl⟩)
    apply hq i
    rcases hm with h|h
    · exact hp h
    exact (saturate_reverse _ _).mp (hp h)
  refine ⟨g,_,fun h => hd (saturate_map _ h),hd,?_⟩
  rwa [g.images.1]

/-- A stronger exclusion test at incidence level: it quantifies over
all finite edge matchings, even without connectivity. Its converse
above supplies a connected gluing and explicit corner quotient. -/
def AvoidsUnordered (S : Set (Path V)) :=
  ∀ (J : Type u) [Fintype J] (W : Type u) (A B : J → Path W), UPairing A B →
    ∀ f : W → V, saturate (imagePaths A f) ≠ saturate (imagePaths B f) →
    ¬ USubsystem S (imagePaths A f) ∧ ¬ USubsystem S (imagePaths B f)

theorem undirected_incidence (P : I → Path V) :
    UndirectedStrong P ↔ (∀ i, (P i).Simple) ∧ Consistent (both P) ∧
      AvoidsUnordered.{max u v,v} (Set.range P) := by
  constructor
  · intro h
    obtain ⟨hs,hc⟩ := strong_regular ((corollary_1_15 P).mp h)
    exact ⟨fun i => hs (false,i),hc,fun _ _ _ _ _ b f => forward_1_13 b f ((u_range P).mpr h)⟩
  rintro ⟨hs,hc,ha⟩
  by_contra hn
  obtain ⟨g,f,_,hd,hsub⟩ := reverse_1_13 hs hc hn
  exact (ha g.Faces g.Vertices _ _ g.pairing.lifted.forget f hd).1
    (USubsystem.refl.choose hsub)
end UniqueShortestPaths
