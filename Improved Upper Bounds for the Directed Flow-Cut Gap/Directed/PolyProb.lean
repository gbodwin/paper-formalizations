import Directed.PolyCost
namespace Directed.Poly
open Maker Height Finset Adaptive Fair Online
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    {L B : ℚ} {w : Family V} {r : ℕ}

def level (n : ℕ) (L : ℚ) := (n+1)*(digits n L+1)
def forks (n : ℕ) (L : ℚ) := max (n^2) (4*level n L+2)

theorem local_sampler {u : V → ℚ} (a : V) (h : ∀ i, Small (digits (Fintype.card V) L) (u i))
    (hu : ∀ i, 0 ≤ u i) :
    FitsBits (forks (Fintype.card V) L) (sampler u (Program.metric G u a)) := by
  let n := Fintype.card V
  let k := digits n L
  have e (i : V) : Small (n*(k+1)) (Program.metric G u a i) := by
    rcases Program.metric_spec G hu a i with eq | ⟨S,_,eq⟩
    · rw [eq]; exact one _
    rw [eq]
    exact (small_sum S u (fun x _ => h x)).mono (Nat.mul_le_mul_right _ (card_le_univ _))
  apply divide_bits _ _ (zero (level n L)) _ (le_max_right ..)
  intro t ht
  unfold level
  rw [Nat.succ_mul,← Nat.add_assoc]
  rcases mem_union.mp (mem_filter.mp ((mem_sort _).mp ht)).1 with he | he
  · obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact (e i).mono (show n*(k+1) ≤ n*(k+1)+k+1 by omega)
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  exact (e i).add (h i)

theorem short_update (h : Ready L (r+1) B w) (s : Short L w)
    (cmp : ℚ → ℚ → Bool) (P : Finset (Pair V)) (U : Finset V) :
    Short L (update G cmp P U w B).1 := by
  simp only [update]
  split
  · exact proposal G h s U
  exact s

theorem compare_bound (h : Ready L (r+1) B w) (s : Short L w)
    (P : Finset (Pair V)) (U : Finset V) :
    let a := weight P U w
    let b := weight P U (Maker.next G U B w)
    let m := 2^(2*mass (Fintype.card V) L)
    b.num.natAbs*a.den ≤ m ∧ a.num.natAbs*b.den ≤ m := by
  have a := total s P U
  have b := total (proposal G h s U) P U
  rw [two_mul,pow_add]
  exact ⟨Nat.mul_le_mul b.1 a.2,Nat.mul_le_mul a.1 b.2⟩

theorem local_demand (L : ℚ) (P : Finset (Pair V)) (h : P.Nonempty) :
    FitsBits (forks (Fintype.card V) L) (demand P h) := by
  unfold demand
  apply uniform_bits
  rw [(sorted P).2.2]
  exact (card_bound P).trans (le_max_left ..)
end Directed.Poly
