import IdDistance
import LightEFTSpanners.CorrectedPolynomialSeed
import LightEFTSpanners.NativeExchangeConnectivity

namespace LightEFTSpanners.NativeWeighted.Layers
open Finset Raw LightSpanners
open scoped NNReal
variable {n m N q : ℕ}

structure Ports (n m N : ℕ) where
  home : Fin N → Fin n
  a : Fin m → Fin N
  b : Fin m → Fin N

namespace Ports
def key (p : Ports n m N) (e : Fin m) := s(p.a e,p.b e)
def inner (p : Ports n m N) : SimpleGraph (Fin N) where
  Adj x y := x ≠ y ∧ p.home x = p.home y
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
instance (p : Ports n m N) : DecidableRel p.inner.Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ p.home x = p.home y))
def up (p : Ports n m N) (A : Ids m) := p.inner ⊔ edgeGraph (A.image p.key)
def down (p : Ports n m N) (A : Ids m) (K : Finset (Key N)) :=
  A.filter fun e => p.key e ∈ K

structure Layout (p : Ports n m N) (G : Graph (Fin n) (Fin m)) (A : Ids m) (q : ℕ) : Prop where
  all : ∀ x, x ∈ G.vertexSet
  link : ∀ e ∈ A, G.IsLink e (p.home (p.a e)) (p.home (p.b e))
  diff : ∀ e ∈ A, p.home (p.a e) ≠ p.home (p.b e)
  inj : Set.InjOn p.key A
  many : ∀ x, ∃ j : Fin (2*q+1) ↪ Fin N, ∀ i, p.home (j i) = x

variable {p : Ports n m N} {G : Graph (Fin n) (Fin m)} {A : Ids m}
variable {F : Finset (Key N)}

theorem outside (h : Layout p G A q) {e : Fin m} (he : e ∈ A) :
    ¬ (p.key e).IsDiag := by
  intro hd
  exact h.diff e he (congrArg p.home (Sym2.mk_isDiag_iff.mp hd))

theorem up_edge (h : Layout p G A q) {B : Ids m} (hs : B ⊆ A) {e : Fin m} (he : e ∈ B) :
    (p.up B).Adj (p.a e) (p.b e) := by
  right
  exact (SimpleGraph.mem_edgeSet _).mp ((mem_edgeGraph _ _).mpr
    ⟨mem_image_of_mem p.key he,outside h (hs he)⟩)

theorem inside (h : Layout p G A q) (hF : F.card ≤ q) (B : Ids m)
    {x y : Fin N} (hh : p.home x = p.home y) :
    (afterFaults (p.up B) F).Reachable x y := by
  classical
  obtain ⟨j,hj⟩ := h.many (p.home x)
  let D := F.biUnion Sym2.toFinset
  have hd : D.card ≤ q*2 := by
    calc
      _ ≤ ∑ z ∈ F, z.toFinset.card := card_biUnion_le
      _ ≤ ∑ _z ∈ F, 2 := sum_le_sum (by intro z _;rw [Sym2.card_toFinset];split <;> decide)
      _ ≤ _ := by simp;omega
  have hbad : ¬ univ.map j ⊆ D := by
    intro hh'
    have := card_le_card hh'
    rw [card_map,card_univ,Fintype.card_fin] at this
    omega
  obtain ⟨z,hz,hn⟩ := not_subset.mp hbad
  obtain ⟨i,_,rfl⟩ := mem_map.mp hz
  have reach (u : Fin N) (hu : p.home u = p.home x) :
      (afterFaults (p.up B) F).Reachable u (j i) := by
    by_cases he : u = j i
    · subst u;exact SimpleGraph.Reachable.rfl
    have hl : (p.up B).Adj u (j i) := Or.inl ⟨he,hu.trans (hj i).symm⟩
    have hnf : s(u,j i) ∉ F := fun hf => hn (mem_biUnion.mpr
      ⟨s(u,j i),hf,Sym2.mem_toFinset.mpr (by simp)⟩)
    exact (show (afterFaults (p.up B) F).Adj u (j i) from SimpleGraph.deleteEdges_adj.mpr ⟨hl,hnf⟩).reachable
  exact (reach x rfl).trans (reach y hh.symm).symm

/-- Port numbering is computable by a product index. -/
def product (d : Rows n m) (q : ℕ) : Ports n m (n*(m+2*q+1)) :=
  let j := @finProdFinEquiv n (m+2*q+1)
  ⟨fun v => (j.symm v).1,fun e => j (d.x e,⟨e.val,by omega⟩),
    fun e => j (d.y e,⟨e.val,by omega⟩)⟩

theorem product_layout {d : Rows n m} {w : Fin m → ℝ≥0} {b : ℕ}
    (hd : Represents d G w A b) (ha : ∀ x, x ∈ G.vertexSet) (q : ℕ) :
    Layout (product d q) G A q := by
  let j := @finProdFinEquiv n (m+2*q+1)
  refine ⟨ha,?_,?_,?_,?_⟩
  · intro e he;simpa only [product,Equiv.symm_apply_apply] using hd.link e he
  · intro e he;simpa only [product,Equiv.symm_apply_apply] using hd.distinct e he
  · intro e _ f _ he
    rw [key,key,Sym2.eq_iff] at he
    rcases he with ⟨h,_⟩|⟨h,_⟩ <;> apply Fin.ext <;> simpa only [product,j,Equiv.symm_apply_apply] using congrArg (fun v => (j.symm v).2.val) h
  · intro x
    refine ⟨⟨fun i => j (x,⟨i.val,by omega⟩),?_⟩,?_⟩
    · intro i k he;exact Fin.ext (congrArg (fun z => z.2.val) (j.injective he))
    · intro i;change (j.symm (j _)).1 = _;rw [Equiv.symm_apply_apply]

end Ports
end LightEFTSpanners.NativeWeighted.Layers
