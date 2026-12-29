import UniqueShortestPaths.Corners

/-! Quotient by the alternating link permutation on all corners. Follow an
outgoing edge to gray and an incoming edge back to color. -/
noncomputable section
namespace UniqueShortestPaths
open scoped Classical
variable {I U V : Type*}
namespace Path
variable {n : ℕ}
def tabulate (f : Fin (n+1) → V) :=
  ending (f (Fin.last _)) (List.ofFn fun i : Fin n => f i.castSucc)

theorem tabulate_nodes (f : Fin (n+1) → V) : (tabulate f).nodes = List.ofFn f := by
  rw [tabulate,(ending_spec _ _).1,List.ofFn_succ',List.concat_eq_append]

theorem slots (f : Fin (n+1) → V) : (tabulate f).sides.length = n := by
  have h := (tabulate f).nodes_count
  rw [tabulate_nodes,List.length_ofFn] at h
  exact (Nat.succ.inj h).symm

theorem at_slot (f : Fin (n+1) → V) (k : Fin ((tabulate f).sides.length+1)) :
    (tabulate f).corner k = f (k.cast (congrArg Nat.succ (slots f))) := by
  simp only [corner,List.get_eq_getElem]
  rw [getElem_congr_coll (tabulate_nodes f), List.getElem_ofFn]
  rfl

theorem tabulate_start (f : Fin (n+1) → V) : (tabulate f).source = f 0 := by
  rw [← corner_zero,at_slot]; rfl
theorem tabulate_finish (f : Fin (n+1) → V) :
    (tabulate f).target = f (Fin.last n) := by
  rw [← corner_last,at_slot]; congr 1
  exact Fin.ext (slots f)

theorem tabulate_side (f : Fin (n+1) → V) (k : Fin n) :
    (tabulate f).sides.get (finCongr (slots f).symm k) = (f k.castSucc,f k.succ) := by
  rw [← endpoints,at_slot,at_slot]; rfl
end Path

def readFaces (P : I → Path V) (L : Corner P → U) (i : I) :=
  Path.tabulate fun j => L ⟨i,j⟩
def readSides (P : I → Path V) (L : Corner P → U) : Side P ≃ Side (readFaces P L) :=
  Equiv.sigmaCongrRight fun i => finCongr (Path.slots (fun j => L ⟨i,j⟩)).symm

theorem read_label (P : I → Path V) (L : Corner P → U) (s : Side P) :
    label (readFaces P L) (readSides P L s) = (L (foot P (.inr s)), L (tip P (.inr s))) := by
  rw [foot_ordinary,tip_ordinary]
  exact Path.tabulate_side (fun j => L ⟨s.1,j⟩) s.2

theorem read_relabel (P : I → Path V) (L : Corner P → U) (f : U → V)
    (h : ∀ s, f (L s) = color P s) (i : I) : (readFaces P L i).relabel f = P i := by
  apply Path.nodes_inj
  rw [Path.relabel_nodes,readFaces,Path.tabulate_nodes,List.map_ofFn,← Path.corner_list (P i)]
  exact congrArg List.ofFn (funext fun j => h ⟨i,j⟩)

namespace Pairing
variable {P Q : I → Path V}
abbrev AllCorners (P Q : I → Path V) := Corner P ⊕ Corner Q
def turn (b : Pairing P Q) : Equiv.Perm (AllCorners P Q) where
  toFun := Sum.elim (Sum.inr ∘ b.outMap) (Sum.inl ∘ b.inMap.symm)
  invFun := Sum.elim (Sum.inr ∘ b.inMap) (Sum.inl ∘ b.outMap.symm)
  left_inv := by rintro (x|x) <;> simp
  right_inv := by rintro (x|x) <;> simp

abbrev Vertex (b : Pairing P Q) := Quotient (Equiv.Perm.SameCycle.setoid b.turn)
def vertex (b : Pairing P Q) : AllCorners P Q → b.Vertex := Quotient.mk _

theorem link (b : Pairing P Q) (x y : AllCorners P Q) :
    b.vertex x = b.vertex y ↔ b.turn.SameCycle x y := Quotient.eq
theorem vertex_turn (b : Pairing P Q) (x : AllCorners P Q) :
    b.vertex x = b.vertex (b.turn x) := (b.link _ _).mpr ⟨1,by rw [zpow_one]⟩

def left (b : Pairing P Q) (x : Corner P) := b.vertex (.inl x)
def right (b : Pairing P Q) (x : Corner Q) := b.vertex (.inr x)
theorem endpoint_gluing (b : Pairing P Q) (d : Dart P) :
    b.left (foot P d) = b.right (foot Q (b.glue d)) ∧
    b.left (tip P d) = b.right (tip Q (b.glue d)) := by
  constructor
  · have he : b.left (foot P d) = b.right (b.outMap (foot P d)) :=
      b.vertex_turn (.inl _)
    simpa [outMap] using he
  have he : b.right (tip Q (b.glue d)) = b.left (b.inMap.symm (tip Q (b.glue d))) :=
    b.vertex_turn (.inr _)
  simpa [inMap] using he.symm

def lifted (b : Pairing P Q) : Pairing (readFaces P b.left) (readFaces Q b.right) where
  start i := by
    have h := (b.endpoint_gluing (.inl i)).2
    rw [show b.glue (.inl i) = .inl i from rfl,tip_close,tip_close] at h
    rw [readFaces,readFaces,Path.tabulate_start,Path.tabulate_start]; exact h
  finish i := by
    have h := (b.endpoint_gluing (.inl i)).1
    rw [show b.glue (.inl i) = .inl i from rfl,foot_close,foot_close] at h
    rw [readFaces,readFaces,Path.tabulate_finish,Path.tabulate_finish]; exact h
  matchSide := (readSides P b.left).symm.trans (b.matchSide.trans (readSides Q b.right))
  same s := by
    obtain ⟨d,rfl⟩ := (readSides P b.left).surjective s
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply,read_label]
    exact Prod.ext (b.endpoint_gluing (.inr d)).1 (b.endpoint_gluing (.inr d)).2

def paint (P Q : I → Path V) : AllCorners P Q → V := Sum.elim (color P) (color Q)
theorem paint_turn (b : Pairing P Q) (x : AllCorners P Q) :
    paint P Q (b.turn x) = paint P Q x := by
  cases x with
  | inl x => exact b.out_label x
  | inr x =>
    exact (b.in_label (b.inMap.symm x)).symm.trans (congrArg _ (b.inMap.apply_symm_apply _))

variable [Finite I]
def project (b : Pairing P Q) : b.Vertex → V :=
  Quotient.lift (paint P Q) (by
    intro x y h
    obtain ⟨n,rfl⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq
      (show b.turn.SameCycle x y from h)
    clear h
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ',Equiv.Perm.mul_apply,b.paint_turn]; exact ih)

theorem left_image (b : Pairing P Q) (i : I) :
    (readFaces P b.left i).relabel b.project = P i :=
  read_relabel P b.left b.project (fun _ => rfl) i
theorem right_image (b : Pairing P Q) (i : I) :
    (readFaces Q b.right i).relabel b.project = Q i :=
  read_relabel Q b.right b.project (fun _ => rfl) i

end Pairing
end UniqueShortestPaths
