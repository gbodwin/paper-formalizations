import PublicGoods.ScaleCost
import PublicGoods.Contact
set_option autoImplicit false
noncomputable section
open Set
namespace PublicGoods.Scale
variable {ι : Type} [Fintype ι] {x b : Vec ι} {E : Economy ι}
def total (E : Economy ι) (x : Vec ι) (r : Rows ι) :=
  ∑ i, ∑ j, cost E x (i,j) (r i j)
def Batch (E : Economy ι) (x : Vec ι) (r : Rows ι) :=
  r ∈ (Icc 0 1) ∧ IsMinOn (total E x) (Icc 0 1) r
def charges (E : Economy ι) (x : Vec ι) (r : Rows ι) (p : ι × ι) :=
  cost E x p (r p.1 p.2)

theorem product_program (E : Economy ι) (hx : x ∈ Box) :
    ConvexOn ℝ (Icc 0 1) (total E x) ∧ ∃ r, Batch E x r := by
  constructor
  · refine ⟨convex_Icc _ _,?_⟩
    intro r hr s hs a b ha hb he
    simp only [total,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      (cost_convex E hx (i,j)).2 ⟨hr.1 i j,hr.2 i j⟩ ⟨hs.1 i j,hs.2 i j⟩ ha hb he
  have hh : ∀ i j : ι, ∃ t ∈ Icc (0:ℝ) 1, IsMinOn (cost E x (i,j)) (Icc 0 1) t :=
    fun i j => isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) (cost_cont E hx (i,j))
  choose r hr hm using hh
  refine ⟨r,⟨fun i j => (hr i j).1,fun i j => (hr i j).2⟩,
    ?_⟩
  intro z hz
  change total E x r ≤ total E x z
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    hm i j ⟨hz.1 i j,hz.2 i j⟩

theorem Batch.le {r : Rows ι} (h : Batch E x r) (_hx : x ∈ Box)
    (i j : ι) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : charges E x r (i,j) ≤ cost E x (i,j) s := by
  classical
  let t := fun k l => if k=i ∧ l=j then s else r k l
  have ht : t ∈ Icc 0 1 := by
    constructor <;> intro k l <;> simp only [Pi.zero_apply,Pi.one_apply,t] <;>
      split <;> first | exact hs.1 | exact hs.2 | exact h.1.1 k l | exact h.1.2 k l
  by_contra! hg
  apply (show total E x r ≤ total E x t from h.2 ht).not_gt
  have he (k l : ι) : cost E x (k,l) (t k l) ≤ cost E x (k,l) (r k l) := by
    unfold t
    split
    · rename_i h'
      obtain ⟨rfl,rfl⟩ := h'
      exact hg.le
    exact le_rfl
  apply Finset.sum_lt_sum (fun k _ => Finset.sum_le_sum fun l _ => he k l)
  refine ⟨i,Finset.mem_univ _,Finset.sum_lt_sum (fun l _ => he i l) ⟨j,Finset.mem_univ _,?_⟩⟩
  simpa [t,charges] using hg

variable [Nonempty ι]
def Minimum {α : Type} (c : Vec α) (m : ℝ) := (∀ i, m ≤ c i) ∧ ∃ i, m = c i

omit [Nonempty ι] in
theorem delta {r : Rows ι} {m : ℝ} (hx : x ∈ Box) (hp : ∀ i, 0 < x i)
    (h : Batch E x r) (hm : Minimum (charges E x r) m) :
    0 < m/2 ∧ m/2 ≤ 1 := by
  obtain ⟨⟨i,j⟩,he⟩ := hm.2
  have h1 : m ≤ 1 := by simpa [charges,cost] using hm.1 (i,i)
  have h2 : 0 < m := he.symm ▸ cost_pos E hx hp (i,j) ⟨h.1.1 i j,h.1.2 i j⟩
  constructor <;> linarith

omit [Nonempty ι] in
theorem margin {r : Rows ι} {m : ℝ} (hx : x ∈ Box) (hp : ∀ i, 0 < x i)
    (h : Batch E x r) (hm : Minimum (charges E x r) m)
    (hn : ∀ y ∈ Icc 0 x, ¬ ∀ i, E.u x i < E.u y i)
    (hb : b ∈ Icc 0 x) (hg : ∀ i, 0 < b i → E.u x i < E.u b i) (i : ι) :
    m/2 < 1-b i/x i := by
  have hd := delta hx hp h hm
  by_cases hi : 0 < b i
  · have hj : ∃ j, b j = 0 := by
      by_contra! hy
      exact hn b hb (fun j => hg j (lt_of_le_of_ne (hb.1 j) (Ne.symm (hy j))))
    obtain ⟨j,hj⟩ := hj
    obtain ⟨hr,he⟩ := cost_witness hx hp hb i j hi hj (hg i hi)
    have hh := ((hm.1 (i,j)).trans (h.le hx i j hr)).trans he.le
    linarith [hd.1]
  have he := le_antisymm (le_of_not_gt hi) (show 0 ≤ b i from hb.1 i)
  have hl : m ≤ 1 := by simpa [charges,cost] using hm.1 (i,i)
  rw [he,zero_div]
  linarith

theorem calibrated {r : Rows ι} {m : ℝ} {z c t : Vec ι}
    (hc : c ∈ Box) (ht : E.u c ≤ t) (ho : E.Opt c t x)
    (hn : E.gain t x ≤ 0) (hp : ∀ i, 0 < x i) (h : Batch E x r)
    (hm : Minimum (charges E x r) m) (hz : Best E x (m/2) z)
    (k : ι) (hk : ∀ i, z i ≤ z k) (hb : E.Possible c t b) : b k = 0 := by
  have hx : x ∈ Box := ⟨ho.1.1,ho.1.2.trans hc.2⟩
  obtain ⟨hu,hw⟩ := Economy.lemma18 hc ht ho hn
  have hl : b ∈ Icc 0 x := ⟨hb.1.1,Economy.lemma19 hc ho hn hb.1 hb.2⟩
  have hg (i) (hi : 0 < b i) := (hu i).trans_lt (hb.2 i hi)
  exact safe hx hp hw (delta hx hp h hm).1 hz k hk hl hg (margin hx hp h hm hw hl hg)
end PublicGoods.Scale
