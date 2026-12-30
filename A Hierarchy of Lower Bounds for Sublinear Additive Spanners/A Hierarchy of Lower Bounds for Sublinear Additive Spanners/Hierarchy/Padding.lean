import Hierarchy.Packing

/-! Extend to exact ambient sizes with isolated vertices. -/
set_option autoImplicit false
namespace Hierarchy
open Fintype
variable {V W : Type} [Nonempty V]

namespace Pad
noncomputable section
variable (ι : V ↪ W)

def back : W → V := Function.invFun ι

@[simp] theorem cancel (x : V) : back ι (ι x) = x := Function.leftInverse_invFun ι.injective x

def graph (G : Graph V) : Graph W where
  adj a b := ι (back ι a) = a ∧ ι (back ι b) = b ∧ G.adj (back ι a) (back ι b)
  symm := fun ⟨a,b,e⟩ => ⟨b,a,G.symm e⟩
  noLoop := fun _ h => G.noLoop _ h.2.2

theorem shortest {G : Graph V} {x y : V} {n : ℕ} (h : Shortest G x y n) :
    Shortest (graph ι G) (ι x) (ι y) n := by
  constructor
  · exact h.1.map ι fun a b e => by simp [graph, e]
  · intro m w
    apply h.2 m
    simpa only [cancel] using w.map (U := G.adj) (back ι) fun _ _ e => e.2.2

def oracle {f : ℕ → ℝ} {s : ℕ} (O : Oracle W f s) : Oracle V f s where
  encode G := O.encode (graph ι G)
  decode b x y := O.decode b (ι x) (ι y)
  sound G x y _ e := by
    obtain ⟨m,w,h⟩ := O.sound (graph ι G) (ι x) (ι y) _ e
    refine ⟨m, ?_, h⟩
    simpa only [cancel] using w.map (U := G.adj) (back ι) fun _ _ u => u.2.2
  stretch _ _ _ _ h := O.stretch _ _ _ _ (shortest ι h)

theorem restrict {G : Graph V} {f : ℕ → ℝ} {E : Finset (W × W)} (h : Spanner (graph ι G) f E) :
    ∃ D : Finset (V × V), Spanner G f D ∧ D.card ≤ E.card := by
  classical
  let p := Prod.map (back ι) (back ι)
  let D := E.image p
  refine ⟨D, ⟨?_, ?_⟩, Finset.card_image_le⟩
  · have h' : ∀ x y, (x,y) ∈ D → G.adj x y := by
      intro x y e
      obtain ⟨⟨a,b⟩,m,hp⟩ := Finset.mem_image.mp e
      change (back ι a, back ι b) = (x,y) at hp
      cases hp
      exact (h.1 _ _ (Or.inl m)).2.2
    rintro x y (m|m)
    · exact h' x y m
    · exact G.symm (h' y x m)
  · intro x y n hn
    obtain ⟨m,w,l⟩ := h.2 _ _ _ (shortest ι hn)
    have he : ∀ a b, arc E a b → arc D (back ι a) (back ι b) := by
      rintro a b (u|u)
      · exact Or.inl (Finset.mem_image_of_mem p u)
      · exact Or.inr (Finset.mem_image_of_mem p u)
    exact ⟨m, by simpa using w.map (back ι) he, l⟩
end
end Pad

/-- Hardness at a given size for *every* subgraph and *every* oracle. -/
def Hard (n : ℕ) (f : ℕ → ℝ) (bound : ℝ) : Prop :=
  (∃ G : Graph (Fin n), ∀ E, Spanner G f E → bound ≤ E.card) ∧
  ∀ s, Oracle (Fin n) f s → bound ≤ s

theorem finiteBound {h m r k n : ℕ} {f : ℕ → ℝ} {b : ℝ}
    (hh : 0 < h) (hr : 0 < r) (hs : (r+2)^overhead h k ≤ m)
    (hn : m^cost h k ≤ n) (hb : b ≤ (m : ℝ)^demand h k)
    (hf : f (length r k) < ((length r k + 2*r^k : ℕ) : ℝ)) : Hard n f b := by
  obtain ⟨P,Q,U,fp,fq,fu,⟨B⟩,_,hu,hv,hq⟩ := family hh hr hs
  have hm : 0 < m := lt_of_lt_of_le (by positivity) hs
  have : Nonempty U := Fintype.card_pos_iff.mp (hm.trans_le hu)
  obtain ⟨ι⟩ : Nonempty (U ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by rw [card_fin]; exact hv.trans hn)
  have l : b ≤ (card Q : ℝ) := hb.trans (by exact_mod_cast hq)
  constructor
  · refine ⟨Pad.graph ι (B.masked (fun _ => True)), ?_⟩
    intro E hE
    obtain ⟨D,g,hD⟩ := Pad.restrict ι hE
    exact l.trans (by exact_mod_cast (B.edgeBound hf g).trans hD)
  · intro s O
    exact l.trans (by exact_mod_cast B.bitBound (Pad.oracle ι O) hf)

end Hierarchy
