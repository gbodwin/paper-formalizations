import VFTEmulators.RejectEvents
namespace VFTEmulators.Reject
open Finset VFTEmulators.Inter Chrono FilterFan
open scoped Classical ENNReal
noncomputable section
variable {V : Type} [DecidableEq V] {S : Graph V}
  {d f τ : ℕ} {x y u v z : V}

open Gadget
variable [Fintype V]
def exceeds (D : View V S 3) (u v : V) (d τ : ℕ) :=
  s(u,v) ∈ D.G ∧
    d^2 < 4*3*(∑ uv ∈ psi D τ 2 s(u,v), (rejected D τ 2 s(u,v) uv).card)

def blocks (D : View V S 3) (X Y W : Finset V) (A : V → Finset V)
    (u v : V) (d M : ℕ) :=
  D.π = id ∧
  ∃ X₀ ⊆ X, ∃ Y₀ ⊆ Y, d ≤ 2*X₀.card ∧ d ≤ 2*Y₀.card ∧
    (∀ y ∈ Y₀, Disjoint W (A y)) ∧
    (∀ y ∈ Y₀, M ≤ W.card * (A y).card) ∧
    (∀ x ∈ X₀, ∀ y ∈ Y₀, ∀ w ∈ W, ∀ a ∈ A y,
      triple D x w a y ∧ D.rank s(w,a) < D.rank s(u,v)) ∧
    (∀ x ∈ X₀, ∀ y ∈ Y₀, triple D x u v y)

theorem joint {X Y W : Finset V} {A : V → Finset V} {M : ℕ}
    (hd : 0 < d) (r : Sym2 V → ℕ) (two : 2 ≤ d) (sep : v ∉ X) (ne : z ≠ v)
    (cx : X.card = d) (cy : Y.card = d)
    (span : Length.Tape V d 3 → Graph V)
    (view : ∀ t, View V (span t) 3)
    (risk : Finset (Length.Tape V d 3)) (small : 8192*risk.card ≤ Fintype.card (Length.Tape V d 3))
    (safe : ∀ t ∉ risk, (∀ i ∈ shortWords X z v ∪ longWords X Y z v, ¬actual hd r t i) →
      blocks (view t) X Y W A u v d M) :
    Fintype.card (Length.Tape V d 3) ≤ 8192 * cutCount
      (fun t => ∀ τ ≤ M, exceeds (view t) u v d τ) := by
  apply probability hd r two sep ne cx cy risk small
  intro t ht misses τ bound
  obtain ⟨idπ,X₀,_,Y₀,_,mx,my,dis,many,prev,final⟩ := safe t ht misses
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < X₀.card)
  obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0 < Y₀.card)
  exact ⟨(final x hx y hy).c.2,violation (view t) idπ mx my hd dis
    (fun j m => bound.trans (many j m)) prev final⟩

end
end VFTEmulators.Reject
