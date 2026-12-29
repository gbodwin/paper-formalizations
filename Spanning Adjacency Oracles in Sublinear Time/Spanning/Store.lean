import Spanning.Probe

/-! The live representation stores no edge set and no proof-state blocks.
All branches in the merge routine depend on row counts or names. -/
namespace Spanning.Sampling
open Finset State
variable {V : Type} [DecidableEq V] [Fintype V]

structure Store (V : Type) where
  names : V → V
  table : V → Row V
  index : Index V

namespace Store

def Realizes (m : Store V) (s : State V) (d : V → ℕ) (b : ℕ) :=
  ∃ t, Represents s t ∧ t.label = m.names ∧ Named t m.table ∧ Ok m.index (vertices t b) d

def fresh (base : V) (order : List V) (names : V → V) (table : V → Row V) (d : V → ℕ) (b : ℕ) :
    Store V :=
  ⟨names,table,populate base d (order.filter (current table names b))⟩

variable {m : Store V} {s t : State V} {d : V → ℕ} {b : ℕ} {e : V × V} {G : Graph V}

theorem fresh_ok (base : V) (order : List V) (listed : order.toFinset = univ)
    (nd : order.Nodup) (r : Represents s t) {a : V → Row V} (ok : Named t a)
    (d : V → ℕ) (b : ℕ) :
    (fresh base order t.label a d b).Realizes s d b :=
  ⟨t,r,rfl,ok,(ok.assemble b order listed nd base d).2⟩

theorem begin_ok (base : V) (order : List V) (listed : order.toFinset = univ)
    (nd : order.Nodup) (d : V → ℕ) :
    (fresh base order id single d 0).Realizes start d 0 :=
  fresh_ok base order listed nd (Represents.refl _) single_named d _

def update (m : Store V) (d : V → ℕ) (b : ℕ) (e : V × V) : Store V × ℕ :=
  let left := current m.table m.names b e.1
  let right := current m.table m.names b e.2
  let u := if left then e.1 else e.2
  let v := if left then e.2 else e.1
  let i := m.names u
  let j := m.names v
  let xs := (m.table i).members
  let z := overwrite m.names j xs
  let r := prepend xs (m.table j)
  let table := fun p => if p=j then r.1 else m.table p
  let l := if left then (m.table (m.names e.1)).members else []
  let h := if right then (m.table (m.names e.2)).members else []
  let erase := l ++ h
  (⟨z.1,table,deleteRows m.index d erase⟩,z.2+r.2+erase.length+l.length)

theorem projection (eq : t.label = m.names) (ok : Named t m.table) (d : V → ℕ)
    (b : ℕ) (e : V × V) :
    let z := mergeAll t m.table m.index d b e
    m.update d b e = (⟨z.1.label,z.2.1,z.2.2.1⟩,z.2.2.2) := by
  simp only [update,← eq,ok.current_iff (Represents.refl t),mergeAll,migration,
    sourceId,targetId,removeList,activeRow]
  rfl

theorem Realizes.next (r : m.Realizes s d b) (he : e ∈ successes G s b) :
    (m.update d b e).1.Realizes (s.merge e) d b ∧
      (m.update d b e).2 ≤ 4*(leaving s b e).card := by
  obtain ⟨t,rep,eq,ok,valid⟩ := r
  obtain ⟨a,c,h,w⟩ := mergeAll_ok rep ok valid he
  rw [projection eq ok]
  exact ⟨⟨_,a,rfl,c,h⟩,w⟩

theorem Realizes.reindex (r : m.Realizes s d b) (base : V) (order : List V)
    (listed : order.toFinset = univ) (nd : order.Nodup) :
    (fresh base order m.names m.table d (b+1)).Realizes s d (b+1) := by
  obtain ⟨t,rep,eq,ok,_⟩ := r
  rw [← eq]
  exact fresh_ok base order listed nd rep ok _ _

theorem Realizes.group (r : m.Realizes s d b) : Ok m.index (vertices s b) d := by
  obtain ⟨_,rep,_,_,valid⟩ := r
  rw [rep.vertices_eq]
  exact valid

theorem Realizes.test (r : m.Realizes s d b) (hg : e ∈ G) :
    useful m.table m.names b e = true ↔ e ∈ successes G s b := by
  obtain ⟨_,rep,eq,ok,_⟩ := r
  rw [← eq]
  exact ok.useful_iff rep hg _

end Store
end Spanning.Sampling
