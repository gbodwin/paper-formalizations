import RoundBound
import LightEFTSpanners.CorrectedBinaryQuery

namespace LightEFTSpanners.NativeWeighted.Layers
open Finset LightSpanners Raw Raw.Binary RationalDistance
open scoped NNReal
variable {n m b : ℕ}
abbrev Ids (m : ℕ) := Finset (Fin m)
structure Rows (n m : ℕ) where
  x : Fin m → Fin n
  y : Fin m → Fin n
  cost : Fin m → ℚ

def Rows.key (d : Rows n m) (e : Fin m) := s(d.x e,d.y e)
structure Represents (d : Rows n m) (G : Graph (Fin n) (Fin m)) (w : Fin m → ℝ≥0)
    (A : Ids m) (b : ℕ) : Prop where
  link : ∀ e ∈ A, G.IsLink e (d.x e) (d.y e)
  distinct : ∀ e ∈ A, d.x e ≠ d.y e
  weight : ∀ e ∈ A, (d.cost e : ℝ) = (w e : ℝ)
  bits : ∀ e ∈ A, Fits b (d.cost e)
  width : 0 < b

namespace Rows
def skeleton (d : Rows n m) (S : Ids m) := edgeGraph (S.image d.key)
instance (d : Rows n m) (S : Ids m) : DecidableRel (d.skeleton S).Adj := by
  intro u v
  exact decidable_of_iff (s(u,v) ∈ S.image d.key ∧ ¬ (s(u,v) : Key n).IsDiag)
    ((mem_edgeGraph _ _).symm.trans (SimpleGraph.mem_edgeSet _))

def costs (d : Rows n m) (S : Ids m) (k : Key n) :=
  (S.filter (fun e => d.key e = k)).image d.cost

def cheapest (d : Rows n m) (S : Ids m) (k : Key n) :=
  if h : (d.costs S k).Nonempty then (d.costs S k).min' h else 0

theorem minimum (d : Rows n m) (S : Ids m) (k : Key n) (hk : k ∈ S.image d.key) :
    ∃ e ∈ S, d.key e = k ∧ d.cheapest S k = d.cost e := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp hk
  have h : (d.costs S (d.key e)).Nonempty :=
    ⟨d.cost e,mem_image.mpr ⟨e,mem_filter.mpr ⟨he,rfl⟩,rfl⟩⟩
  obtain ⟨a,ha,ha'⟩ := mem_image.mp (min'_mem _ h)
  exact ⟨a,(mem_filter.mp ha).1,(mem_filter.mp ha).2,by rw [cheapest,dite_eq_left h,ha']⟩

theorem price_le (d : Rows n m) {S : Ids m} {e : Fin m} (he : e ∈ S) :
    d.cheapest S (d.key e) ≤ d.cost e := by
  have h : d.cost e ∈ d.costs S (d.key e) :=
    mem_image.mpr ⟨e,mem_filter.mpr ⟨he,rfl⟩,rfl⟩
  rw [cheapest,dite_eq_left (show (d.costs S (d.key e)).Nonempty from ⟨_,h⟩)]
  exact min'_le _ _ h

variable {d : Rows n m} {G : Graph (Fin n) (Fin m)} {w : Fin m → ℝ≥0} {A S : Ids m}
theorem price_ok (hd : Represents d G w A b) (hs : S ⊆ A) (k : Key n) :
    Fits b (d.cheapest S k) ∧ 0 ≤ d.cheapest S k := by
  by_cases h : k ∈ S.image d.key
  · obtain ⟨e,he,_,hp⟩ := d.minimum S k h
    rw [hp]
    exact ⟨hd.bits _ (hs he),by exact_mod_cast
      (show (0:ℝ) ≤ d.cost e by rw [hd.weight _ (hs he)];positivity)⟩
  · have hz : ¬ (d.costs S k).Nonempty := by
      rintro ⟨_,hm⟩
      obtain ⟨e,he,_⟩ := mem_image.mp hm
      exact h (mem_image.mpr ⟨e,mem_filter.mp he⟩)
    rw [cheapest,dite_eq_right hz]
    exact ⟨Fits.zero.widen hd.width,le_rfl⟩

theorem project_walk (hd : Represents d G w A b) (hs : S ⊆ A)
    {u v : G.vertexSet} (p : Walk G S ∅ u v) :
    ∃ r : (d.skeleton S).Walk u.val v.val, walkWeight (fun k => (d.cheapest S k:ℝ)) r ≤ p.weight w := by
  induction p with
  | nil => exact ⟨.nil,by simp [Walk.weight]⟩
  | @cons u v z e l he hf p ih =>
    obtain ⟨r,hr⟩ := ih
    have hk : d.key e = s(u.val,v.val) := (hd.link e (hs he)).isLink_iff_sym2_eq.mp l
    have adj : (d.skeleton S).Adj u.val v.val := by
      rw [← SimpleGraph.mem_edgeSet,skeleton,mem_edgeGraph,← hk]
      exact ⟨mem_image_of_mem _ he,fun h => hd.distinct _ (hs he) (Sym2.mk_isDiag_iff.mp h)⟩
    refine ⟨.cons adj r,?_⟩
    rw [walkWeight_cons,Walk.weight,NNReal.coe_add,← hk,← hd.weight _ (hs he)]
    exact add_le_add (by exact_mod_cast d.price_le he) hr

theorem lift_walk (hd : Represents d G w A b) (hs : S ⊆ A)
    {u v : Fin n} (r : (d.skeleton S).Walk u v) (hu : u ∈ G.vertexSet) (hv : v ∈ G.vertexSet) :
    ∃ p : Walk G S ∅ ⟨u,hu⟩ ⟨v,hv⟩, (p.weight w:ℝ) = walkWeight (fun k => (d.cheapest S k:ℝ)) r := by
  induction r with
  | nil => exact ⟨.nil _,by simp [Walk.weight]⟩
  | @cons u v z huv r ih =>
    have hk := ((mem_edgeGraph _ _).mp ((d.skeleton S).mem_edgeSet.mpr huv)).1
    obtain ⟨e,he,hkey,hprice⟩ := d.minimum S _ hk
    have l := (hd.link e (hs he)).isLink_iff_sym2_eq.mpr hkey
    obtain ⟨p,hp⟩ := ih l.right_mem hv
    refine ⟨.cons e l he (by simp) p,?_⟩
    rw [Walk.weight,NNReal.coe_add,walkWeight_cons,hp,hprice,hd.weight _ (hs he)]

end Rows
end LightEFTSpanners.NativeWeighted.Layers
