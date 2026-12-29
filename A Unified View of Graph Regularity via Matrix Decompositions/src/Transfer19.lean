import Margins19
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Uniform
variable {V J L : Type} [Fintype V] [Fintype J] [Fintype L]

def Reads (g : V → L) (S : V → Bool) := ∀ i j, g i = g j → S i = S j

omit [Fintype V] [Fintype J] [Fintype L] in
theorem observable {f : V → J} {g : V → L} (hf : Split g f)
    {D : J × J → Cut V} (hr : ∀ b, Reads g (D b).1) (ht : ∀ b, Reads g (D b).2)
    (b : J × J) : Sees g (cells f D b) := by
  intro p q h
  have u : g p.1 = g q.1 := congrArg Prod.fst h
  have v : g p.2 = g q.2 := congrArg Prod.snd h
  simp [inside,cells,mask,hf _ _ u,hf _ _ v,hr b _ _ u,ht b _ _ v]

omit [Fintype L] in
theorem transfer_bound [Nonempty J] (G : Graph V) {d : V → ℝ} (hd : ∀ i, 0 < d i)
    {α : ℝ} (ha : 0 < α) (he : ∀ i, 0 < observed G.adj α i)
    {f : V → J} {g : V → L} (hf : Split g f) {D : J × J → Cut V}
    (hr : ∀ b, Reads g (D b).1) (ht : ∀ b, Reads g (D b).2)
    {B : ℝ} (bound : ∀ C, Within f C → (∀ b, Sees g (C b)) →
      tests (G.adj - coarse G.adj d f) C ≤ B) :
    tests (G.adj - coarse G.adj (observed G.adj α) f) (cells f D) ≤
      3 * B + 2 * Fintype.card V * α := by
  let A := G.adj
  let e := observed A α
  have h1 := bound _ (within_cells f D) (observable hf hr ht)
  have h2 := drift_total A G.adj_nonneg ha he hd f (fun a b => (D (a,b)).1)
    (B := B) (fun j => bound _ (within_cells f _) (observable hf
      (fun b => hr (b.1, j b.1)) (fun _ _ _ _ => rfl)))
  have h3 := drift_total A G.adj_nonneg ha he hd f (fun a b => (D (b,a)).2)
    (B := B) (fun j => bound _ (within_cells f _) (observable hf
      (fun b => ht (j b.1,b.1)) (fun _ _ _ _ => rfl)))
  have sym (a b) : M A f (a,b) = M A f (b,a) := swap_sum A f (b,a) G.adj_symm
  have h4 : ∑ b : J × J, M A f b * drift f e d b.2 (D b).2 ≤ Fintype.card V * α + B := by
    rw [Fintype.sum_prod_type,sum_comm]
    simpa only [sym] using h3
  rw [← Fintype.sum_prod_type' ] at h2
  apply le_trans _ (le_trans (add_le_add (add_le_add h1 h2) h4) (le_of_eq (by ring)))
  unfold tests
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro b _
  rw [rect_sub,rect_sub,cells,formula _ he,formula _ hd]
  exact product_error (sum_nonneg (fun p _ => G.adj_nonneg p))
    (frac_bounds f he (D b).1 b.1) (frac_bounds f hd (D b).2 b.2) _

def localMat (A : Mat V) (f : V → J) (b : J × J) : Mat V :=
  fun p => if block f p = b then A p else 0

omit [Fintype J] in
theorem locality (A : Mat V) (f : V → J) (b : J × J) (D : Cut V) :
    rect (localMat A f b) D = rect A (mask f b D) := by
  apply sum_congr rfl
  intro p _
  rcases b with ⟨u,v⟩
  by_cases h : f p.1 = u <;> by_cases e : f p.2 = v <;> simp [localMat,mask,inside,block,h,e]

def findAll (A : Mat V) (f : V → J) (find : Mat V → Cut V) :=
  fun b => find (localMat A f b)

theorem compete (A : Mat V) {f : V → J} {C : J × J → Cut V} (hc : Within f C)
    {find : Mat V → Cut V} {K : ℝ} (oracle : Oracle.Guarantee find K) :
    tests A C ≤ K * tests A (cells f (findAll A f find)) := by
  rw [tests,tests,mul_sum]
  apply sum_le_sum
  intro b _
  have h : rect A (C b) = rect (localMat A f b) (C b) := by
    apply sum_congr rfl
    intro p _
    by_cases t : inside (C b) p
    · have e : block f p = b := hc b p t
      simp [localMat,e]
    · simp [t]
  rw [h,cells,← locality]
  exact oracle _ _

end GraphRegularity.Uniform
