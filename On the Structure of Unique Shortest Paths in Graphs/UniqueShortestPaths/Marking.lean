import UniqueShortestPaths.EdgeSides

/-! Mark each geometric edge at its midpoint. Recover the incidence
record on the surface vertices, before projection to the target graph. -/
noncomputable section
namespace UniqueShortestPaths.Pairing
open Surface Topology Set
open scoped Classical unitInterval
variable {J V W : Type*} {P Q : J → Path V}

def reread (A : J → Path V) (L : Corner A → W) : Dart A ≃ Dart (readFaces A L) :=
  Equiv.sumCongr (Equiv.refl _) (readSides A L)

theorem read_ends (A : J → Path V) (L : Corner A → W) (d : Dart A) :
    ends (readFaces A L) (reread A L d) = (L (foot A d),L (tip A d)) := by
  cases d with
  | inl i =>
    change ((readFaces A L i).target,(readFaces A L i).source) = _
    rw [foot_close,tip_close,readFaces,Path.tabulate_finish,Path.tabulate_start]
  | inr s => exact read_label A L s

variable (b : Pairing P Q)
def mark (d : Dart P) := b.edge (.inl d) (signed false 1)

theorem mark_inj : Function.Injective b.mark :=
  fun i j e => (b.edge_unique (d := .inl i) (e := .inl j) (w := signed false 1)
    ((inner_signed false 1).mpr zero_lt_one) e).1

variable [Finite J] [TopologicalSpace J] [DiscreteTopology J]

def midReading {D : Type*} (c : Bool) (e : D ≃ Dart P) :
    Reading (b.family c) b.mark e where
  piece d := fillAll (b.family c) ⁻¹' {b.mark (e d)}
  closed _ := isClosed_singleton.preimage (fillAll_cont _)
  hits d := by
    obtain ⟨p,h,_⟩ := b.unique_side c (e d) ((inner_signed false 1).mpr zero_lt_one)
    exact ⟨p,h,h⟩
  names d p he := by
    refine ⟨e.symm d,?_,?_⟩
    · change fillAll (b.family c) p = b.mark (e (e.symm d))
      rwa [Equiv.apply_symm_apply]
    intro i hi
    exact e.eq_symm_apply.mpr (b.mark_inj (Eq.trans (Eq.symm hi) he))
  faithful _ _ _ h k := b.mark_inj (Eq.trans (Eq.symm k) h)

def toBoard : Board (readFaces P b.left) (readFaces Q b.right) (Dart P) b.scheme.Space where
  F := b.family false
  G := b.family true
  mark := b.mark
  left := (reread P b.left).symm
  right := (reread Q b.right).symm.trans b.glue.symm
  arc _ := rfl
  weak := b.disk_weak false
  colorful := b.disk_interiors false
  gray := b.disk_interiors true
  front d := b.colored_side false d ((inner_signed false 1).mpr zero_lt_one)
  back d := b.colored_side true d ((inner_signed false 1).mpr zero_lt_one)
  readF := b.midReading false _
  readG := b.midReading true _

theorem directed_board : b.toBoard.Directed := by
  refine ⟨fun d => (b.left (foot P d),b.left (tip P d)),?_,?_⟩
  · intro t
    obtain ⟨d,rfl⟩ := (reread P b.left).surjective t
    rw [read_ends]
    simp [toBoard]
  intro t
  obtain ⟨d,rfl⟩ := (reread Q b.right).surjective t
  obtain ⟨s,rfl⟩ := b.glue.surjective d
  rw [read_ends]
  simp only [toBoard,Equiv.trans_apply,Equiv.symm_apply_apply]
  exact Prod.ext (b.endpoint_gluing s).1.symm (b.endpoint_gluing s).2.symm

end UniqueShortestPaths.Pairing
