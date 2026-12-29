import Spanning.BoardRead

namespace Spanning.Lower.Exposure
open Finset
variable {n b s h : ℕ} {V : Type}

/-- Independent blocks of port pairs, with unused labels isolated.
A vertex has s left and s right copies in its own block. -/
structure Layout (n b : ℕ) (V : Type) (s : ℕ) where
  label : (Fin b × V × Bool × Fin s) ↪ Vertex n
  owner : Vertex n → Fin b × V
  on_label : ∀ j v t i, owner (label (j,v,t,i)) = (j,v)
  rank : PortPair V s ↪ ℕ

namespace Layout
variable (L : Layout n b V s)

def wire (j : Fin b) (a r : PortPair V s) :=
  (L.label (j,a.1,false,a.2.1),L.label (j,r.1,true,a.2.2))

def edge (j : Fin b) (a r : PortPair V s) :=
  if L.rank a < L.rank r then L.wire j a r else L.wire j r a

def image (X : Board b V s) (t : Fin b × PortPair V s) :=
  let e := L.edge t.1 t.2 (reply t.2 (X t.1))
  key e.1 e.2

def mark (X : Board b V s) (t : Fin b × PortPair V s) :=
  decide (L.rank t.2 < L.rank (reply t.2 (X t.1)))

theorem wire_sep (j : Fin b) (a r : PortPair V s) :
    (L.wire j a r).1 ≠ (L.wire j a r).2 := by
  intro z
  have m := L.label.injective z
  simp at m

theorem wire_unique {j k : Fin b} {a r u v : PortPair V s}
    (eq : key (L.wire j a r).1 (L.wire j a r).2 =
      key (L.wire k u v).1 (L.wire k u v).2) : j = k ∧ a = u := by
  rcases Frame.key_cases eq with e|e
  · have x := L.label.injective e.1
    have y := L.label.injective e.2
    simp only [Prod.mk.injEq] at x y
    exact ⟨x.1,Prod.ext x.2.1 (Prod.ext x.2.2.2 y.2.2.2)⟩
  · have g := L.label.injective e.1
    simp at g

theorem double (X : Board b V s) :
    Function.Injective (fun t => (L.image X t,L.mark X t)) := by
  rintro ⟨j,a⟩ ⟨k,u⟩ eq
  obtain ⟨e,z⟩ := Prod.mk.inj eq
  have w : L.rank a < L.rank (reply a (X j)) ↔ L.rank u < L.rank (reply u (X k)) := by
    simpa [mark] using z
  simp only [image,edge] at e
  by_cases m : L.rank a < L.rank (reply a (X j))
  · rw [ite_eq_left m,ite_eq_left (w.mp m)] at e
    obtain ⟨rfl,rfl⟩ := L.wire_unique e
    rfl
  · rw [ite_eq_right m,ite_eq_right (mt w.mpr m)] at e
    obtain ⟨rfl,t⟩ := L.wire_unique e
    have ueq := congrArg (X j).M.mate t
    simp only [reply,Matching.inv] at ueq
    exact Prod.ext rfl ueq

variable [Fintype V]

def graph (X : Board b V s) := univ.image (L.image X)

theorem simple (X : Board b V s) : Simple (L.graph X) := by
  intro e m
  obtain ⟨⟨j,a⟩,_,rfl⟩ := mem_image.mp m
  simp only [image,edge]
  split <;> exact Packed.key_lt (L.wire_sep _ _ _)

theorem sparse (X : Board b V s) (H : Graph (Vertex n)) :
    (univ.filter fun t => L.image X t ∈ H).card ≤ 2*H.card := by
  have c : (H ×ˢ (univ : Finset Bool)).card = 2*H.card := by simp [mul_comm]
  rw [← c]
  exact card_le_card_of_injOn (fun t => (L.image X t,L.mark X t))
    (fun _ m => mem_product.mpr ⟨(mem_filter.mp m).2,mem_univ _⟩) (L.double X).injOn

end Layout
end Spanning.Lower.Exposure
