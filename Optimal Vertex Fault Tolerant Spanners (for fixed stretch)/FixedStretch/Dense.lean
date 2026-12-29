import FixedStretch.Palette
import FixedStretch.HostRate
namespace FixedStretch.Rectangle
open Finset SimpleGraph Grouping
attribute [local instance] Classical.propDecidable
variable {X : Type} [Fintype X] [DecidableEq X]

def Valid (U W : Finset X) (f : ℕ) (H K : SimpleGraph X) : Prop :=
  ∀ D : Fault X, Legal H .edge f D → ∀ a ∈ U, ∀ b ∈ W,
    (H.deleteEdges D.links).Adj a b →
    ∃ p : (K.deleteEdges D.links).Walk a b, p.length ≤ 3

def Solves (U W : Finset X) (f b : ℕ) : Prop :=
  ∃ c : SimpleGraph X → Fin (2^b), ∀ H K, c H = c K → Valid U W f H K

omit [Fintype X] [DecidableEq X] in
theorem shrink {Y : Type} [Fintype Y] (c : SimpleGraph X → Y) {b : ℕ}
    (h : Fintype.card Y ≤ 2^b) :
    ∃ e : SimpleGraph X → Fin (2^b), ∀ H K, e H = e K → c H = c K := by
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card Y ≤ Fintype.card (Fin (2^b)) by simpa using h)
  exact ⟨g ∘ c,fun _ _ h => g.injective h⟩

noncomputable def links (H : SimpleGraph X) (A B : Finset X) :=
  ((A ×ˢ B).filter fun z => H.Adj z.1 z.2).image fun z => s(z.1,z.2)

def Large (U W A B : Finset X) (r : ℕ) : Prop :=
  A ⊆ U ∧ B ⊆ W ∧ U.card < ratio r*A.card ∧ W.card < ratio r*B.card

def Rich (K : SimpleGraph X) (U W : Finset X) (r f : ℕ) : Prop :=
  ∀ A B, Large U W A B r → f < (links K A B).card

noncomputable def nbr (H : SimpleGraph X) (W : Finset X) (a : X) := W.filter (H.Adj a)

def oneSide (n r u w : ℕ) := (w/r+1+width n)*u

theorem rows (U W : Finset X) (r : ℕ) (hr : 0 < r) :
    ∃ c : SimpleGraph X → Fin (2^oneSide (Fintype.card X) r U.card W.card),
    ∀ H K, c H = c K → ∀ a ∈ U, ∀ b ∈ W, H.Adj a b → ¬K.Adj a b →
      W.card < ratio r * (nbr K W a \ nbr H W a).card := by
  obtain ⟨col,hcol⟩ := palette W r hr
  let c := fun (H : SimpleGraph X) (a : U) =>
    (col (nbr H W a), (⟨(nbr H W a).card, Nat.lt_succ_of_le (card_le_univ _)⟩ :
      Fin (Fintype.card X+1)))
  obtain ⟨e,he⟩ := shrink c (b := oneSide (Fintype.card X) r U.card W.card) (by
    simp only [Fintype.card_fun,Fintype.card_coe,Fintype.card_prod,Fintype.card_fin,
      oneSide,pow_mul,pow_add]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (width_spec _)) _)
  refine ⟨e,?_⟩
  intro H K eq a ha b hb hh hk
  have hx := Prod.mk.inj (congrFun (he H K eq) ⟨a,ha⟩)
  refine hcol (nbr H W a) (filter_subset _ _) (nbr K W a) (filter_subset _ _)
    hx.1 (congrArg Fin.val hx.2) ?_
  intro hn
  have hm : b ∈ nbr H W a := mem_filter.mpr ⟨hb,hh⟩
  rw [hn] at hm
  exact hk (mem_filter.mp hm).2

def denseBits (n r u w : ℕ) := oneSide n r u w + oneSide n r w u

theorem dense (U W : Finset X) (r f : ℕ) (hr : 0 < r) :
    ∃ c : SimpleGraph X → Fin (2^denseBits (Fintype.card X) r U.card W.card),
    ∀ H K, c H = c K → Rich K U W r f → Valid U W f H K := by
  obtain ⟨x,hx⟩ := rows U W r hr
  obtain ⟨y,hy⟩ := rows W U r hr
  obtain ⟨c,hc⟩ := shrink (fun H => (x H,y H))
    (b := denseBits (Fintype.card X) r U.card W.card) (by simp [denseBits,pow_add])
  refine ⟨c,?_⟩
  intro H K eq rich D hd a ha b hb e
  obtain ⟨he,hs⟩ := deleteEdges_adj.mp e
  by_cases hk : K.Adj a b
  · exact ⟨.cons (deleteEdges_adj.mpr ⟨hk,hs⟩) .nil,by simp⟩
  obtain ⟨ex,ey⟩ := Prod.mk.inj (hc H K eq)
  let A := nbr K U b \ nbr H U b
  let B := nbr K W a \ nbr H W a
  have hbig := rich A B ⟨sdiff_subset.trans (filter_subset _ _),
    sdiff_subset.trans (filter_subset _ _),hy H K ey b hb a ha he.symm (fun h => hk h.symm),
    hx H K ex a ha b hb he hk⟩
  obtain ⟨z,hz,hout⟩ := exists_mem_notMem_of_card_lt_card (hd.2.1.trans_lt hbig)
  obtain ⟨⟨u,v⟩,huv,rfl⟩ := mem_image.mp hz
  obtain ⟨hprod,he'⟩ := mem_filter.mp huv
  obtain ⟨hu,hv⟩ := mem_product.mp hprod
  have survive (t w : X) (S : Finset X) (hw : w ∈ nbr K S t \ nbr H S t) :
      (K.deleteEdges D.links).Adj t w := by
    obtain ⟨hwk,hwh⟩ := mem_sdiff.mp hw
    obtain ⟨hm,hadj⟩ := mem_filter.mp hwk
    exact deleteEdges_adj.mpr ⟨hadj,fun h => hwh (mem_filter.mpr ⟨hm,hd.2.2 _ h⟩)⟩
  have mid : (K.deleteEdges D.links).Adj u v := deleteEdges_adj.mpr ⟨he',hout⟩
  exact ⟨.cons (survive a v W hv) (.cons mid.symm (.cons (survive b u U hu).symm .nil)),
    by simp⟩

end FixedStretch.Rectangle
