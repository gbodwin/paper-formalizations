import DirectedFlowCutGap.ClosedNaturalVector
import DirectedFlowCutGap.EncodedUnitCostReplication

/-! Retain the two binary coordinates of each uniform-chain clone. -/
namespace DirectedFlowCutGap.ClosedCloneVector

open Polynomial
open EncodedUnitCostReplication (Clone)
open EncodedSequenceAccess (Value)

private def vertices {m n : ℕ} {k : Vector ℕ m} (labels : Vector (Clone k) n) : Vector ℕ n :=
  labels.map fun c => c.1.val

private def positions {m n : ℕ} {k : Vector ℕ m} (labels : Vector (Clone k) n) : Vector ℕ n :=
  labels.map fun c => c.2.val

structure Packed {m n : ℕ} {k : Vector ℕ m} (labels : Vector (Clone k) n) where
  vertexWords : Value
  positionWords : Value
  vertex_words : vertexWords=(ClosedNaturalVector.encode (vertices labels)).1
  position_words : positionWords=(ClosedNaturalVector.encode (positions labels)).1

def encode {m n : ℕ} {k : Vector ℕ m} (labels : Vector (Clone k) n) : Packed labels × ℕ :=
  let keys := ClosedNaturalVector.encode (vertices labels)
  let indices := ClosedNaturalVector.encode (positions labels)
  (⟨keys.1,indices.1,rfl,rfl⟩,keys.2+indices.2+8)

private theorem vertex_value {m n : ℕ} {k : Vector ℕ m} {labels : Vector (Clone k) n}
    (stored : Packed labels) (i : Fin n) :
    (ClosedNaturalVector.read stored.vertexWords i).1=labels[i.val].1.val := by
  rw [stored.vertex_words,ClosedNaturalVector.read_value]
  simp only [vertices,Vector.getElem_map]

private theorem position_value {m n : ℕ} {k : Vector ℕ m} {labels : Vector (Clone k) n}
    (stored : Packed labels) (i : Fin n) :
    (ClosedNaturalVector.read stored.positionWords i).1=labels[i.val].2.val := by
  rw [stored.position_words,ClosedNaturalVector.read_value]
  simp only [positions,Vector.getElem_map]

def read {m n : ℕ} {k : Vector ℕ m} {labels : Vector (Clone k) n}
    (stored : Packed labels) (i : Fin n) : Clone k × ℕ :=
  let key := ClosedNaturalVector.read stored.vertexWords i
  let offset := ClosedNaturalVector.read stored.positionWords i
  let v : Fin m := ⟨key.1,by
    rw [show key.1=labels[i.val].1.val from vertex_value stored i]
    exact labels[i.val].1.isLt⟩
  let j : Fin k[v.val] := ⟨offset.1,by
    have same : v=labels[i.val].1 := Fin.ext (vertex_value stored i)
    rw [same,show offset.1=labels[i.val].2.val from position_value stored i]
    exact labels[i.val].2.isLt⟩
  (⟨v,j⟩,key.2+offset.2+8)

private theorem clone_ext {m : ℕ} {k : Vector ℕ m} {a b : Clone k}
    (vertex : a.1=b.1) (offset : a.2.val=b.2.val) : a=b := by
  obtain ⟨v,i⟩ := a
  obtain ⟨w,j⟩ := b
  change v=w at vertex
  change i.val=j.val at offset
  subst w
  have same : i=j := Fin.ext offset
  rw [same]

theorem read_value {m n : ℕ} {k : Vector ℕ m} {labels : Vector (Clone k) n}
    (stored : Packed labels) (i : Fin n) : (read stored i).1=labels[i.val] :=
  clone_ext (Fin.ext (vertex_value stored i)) (position_value stored i)

def encodeBudget {R : Type*} [Semiring R] (B : R) : R := 2*ClosedNaturalVector.encodeBudget B B+8

def readBudget {R : Type*} [Semiring R] (B : R) : R := 2*ClosedNaturalVector.readBudget B+8

private theorem vertices_fit {m n B : ℕ} {k : Vector ℕ m} (labels : Vector (Clone k) n)
    (base : m≤B) (i : Fin n) : (vertices labels)[i.val].size≤B := by
  simp only [vertices,Vector.getElem_map]
  exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (labels[i.val].1.isLt.le.trans base)

private theorem positions_fit {m n B : ℕ} {k : Vector ℕ m} (labels : Vector (Clone k) n)
    (counts : ∀ v : Fin m, k[v.val]≤B) (i : Fin n) : (positions labels)[i.val].size≤B := by
  simp only [positions,Vector.getElem_map]
  exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (labels[i.val].2.isLt.le.trans (counts labels[i.val].1))

theorem encode_paid {m n B : ℕ} {k : Vector ℕ m} (labels : Vector (Clone k) n)
    (base : m≤B) (expanded : n≤B) (counts : ∀ v : Fin m, k[v.val]≤B) :
    (encode labels).2≤encodeBudget B := by
  have first := ClosedNaturalVector.encode_paid (vertices labels) (vertices_fit labels base)
  have second := ClosedNaturalVector.encode_paid (positions labels) (positions_fit labels counts)
  have larger : ClosedNaturalVector.encodeBudget n B≤ClosedNaturalVector.encodeBudget B B := by
    unfold ClosedNaturalVector.encodeBudget
    gcongr
  simp only [encodeBudget,two_mul]
  exact Nat.add_le_add_right (Nat.add_le_add (first.trans larger) (second.trans larger)) 8

theorem read_paid {m n B : ℕ} {k : Vector ℕ m} {labels : Vector (Clone k) n}
    (stored : Packed labels) (base : m≤B) (expanded : n≤B) (counts : ∀ v : Fin m, k[v.val]≤B) (i : Fin n) :
    (read stored i).2≤readBudget B := by
  have first : (ClosedNaturalVector.read stored.vertexWords i).2≤ClosedNaturalVector.readBudget B := by
    rw [stored.vertex_words]
    exact ClosedNaturalVector.read_paid _ _ expanded (vertices_fit labels base)
  have second : (ClosedNaturalVector.read stored.positionWords i).2≤ClosedNaturalVector.readBudget B := by
    rw [stored.position_words]
    exact ClosedNaturalVector.read_paid _ _ expanded (positions_fit labels counts)
  simp only [readBudget,two_mul]
  exact Nat.add_le_add_right (Nat.add_le_add first second) 8

theorem encodeBudget_eval (B : Polynomial ℕ) (x : ℕ) : (encodeBudget B).eval x=encodeBudget (B.eval x) := by
  simp only [encodeBudget,ClosedNaturalVector.encodeBudget_eval,eval_mul,eval_add,eval_ofNat]

theorem readBudget_eval (B : Polynomial ℕ) (x : ℕ) : (readBudget B).eval x=readBudget (B.eval x) := by
  simp only [readBudget,ClosedNaturalVector.readBudget_eval,eval_mul,eval_add,eval_ofNat]

end DirectedFlowCutGap.ClosedCloneVector
