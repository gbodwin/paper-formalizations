import Spanning.Targets
import Spanning.SpokeCost

namespace Spanning
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {G : Graph V}
  {c : V → V} {m : Mode} {live : V → Bool} {L r : ℕ}
  {w : V → Finset V} {x y : V}

theorem witness (hit : RowHit (targets G m c live L) L r w)
    (ne : c x ≠ c y) (big : L ≤ r*massRows (targets G m c live L (m.key c x y))) :
    let D := (build G m c (keptStream w live)).dict
    m.key c x y ∈ D ∨ m.key c y x ∈ D := by
  obtain ⟨v,found⟩ := hit _ big
  obtain ⟨u,hu,ht⟩ := not_disjoint_iff.mp found
  obtain ⟨av,au,_,eq⟩ := (mem_filter.mp ht).2
  have used : (v,u) ∈ keptStream w live :=
    List.mem_filter.mpr ⟨in_stream.mpr hu,by simp [av,au]⟩
  cases m with
  | three =>
    change (v,c u) = (x,c y) at eq
    obtain ⟨rfl,ey⟩ := Prod.mk.inj eq
    left
    change (v,c y) ∈ _
    rw [← ey]
    exact scanned_three _ _ _ used (by rwa [ey])
  | five =>
    change (c v,c u) = (c x,c y) at eq
    obtain ⟨ex,ey⟩ := Prod.mk.inj eq
    have different : c v ≠ c u := by rwa [ex,ey]
    have a := scanned_five G c ⟨spokes G c,∅⟩ used different
    rw [ex,ey] at a
    exact a

variable {n : ℕ}

def canonicalRows (S : (Vertex n × Vertex n) → Vertex n → Finset (Vertex n))
    (A : Graph (Vertex n)) (L r : ℕ) :=
  (thinRows S A L r).image (fun e => key e.1 e.2)

theorem canonical_bound (S : (Vertex n × Vertex n) → Vertex n → Finset (Vertex n))
    (A : Graph (Vertex n)) (L r : ℕ) :
    r*(canonicalRows S A L r).card ≤ A.card*L :=
  (Nat.mul_le_mul_left _ card_image_le).trans (row_limit ..)

theorem off_cluster {G : Graph (Vertex n)} {c : Vertex n → Vertex n}
    {live : Vertex n → Bool} {w : Vertex n → Finset (Vertex n)}
    {A : Finset (Vertex n)} {x y : Vertex n} (e : Link G x y)
    (valid : ∀ v, live v = true → c v ∈ A)
    (hit : RowHit (targets G m c live L) L r w)
    (a : live x = true) (b : live y = true) (lo : Color.deg G x ≤ 2*L)
    (ne : c x ≠ c y)
    (miss : m.key c x y ∉ (build G m c (keptStream w live)).dict)
    (back : m.key c y x ∉ (build G m c (keptStream w live)).dict) :
    key x y ∈ canonicalRows (targets G m c live L) (boxes m A) L r := by
  have small : r*massRows (targets G m c live L (m.key c x y)) < L := by
    by_contra! big
    exact (witness hit ne big).elim miss back
  apply mem_image.mpr
  refine ⟨(x,y),mem_biUnion.mpr ⟨m.key c x y,mem_filter.mpr
    ⟨key_box m (valid _ a) (valid _ b),small⟩,row_mem ?_⟩,rfl⟩
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,e⟩,a,b,lo,rfl⟩

end Spanning
