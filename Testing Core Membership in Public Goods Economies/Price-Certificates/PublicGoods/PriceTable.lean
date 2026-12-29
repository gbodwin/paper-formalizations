import PublicGoods.PriceTest
set_option autoImplicit false
noncomputable section
open Set
open scoped Classical
namespace PublicGoods.Economy
variable {ι : Type} [Fintype ι]

def asPrice (w : Rows ι) : Price ι :=
  LinearMap.toContinuousLinearMap {
    toFun := fun Y => ∑ i, ∑ j, Y i j * w i j
    map_add' := by intros; simp [add_mul,Finset.sum_add_distrib]
    map_smul' := by intros; simp [mul_assoc,Finset.mul_sum]
  }

theorem asPrice_apply (w Y : Rows ι) :
    asPrice w Y = ∑ i, ∑ j, Y i j * w i j := rfl

theorem asPrice_entry (w : Rows ι) (i j : ι) :
    asPrice w (entry i j) = w i j := by simp [asPrice_apply,entry,ite_and]

theorem asPrice_eta (p : Price ι) : asPrice (fun i j => p (entry i j)) = p := by
  apply ContinuousLinearMap.ext
  intro Y
  exact (entries p Y).symm

def UnitTable (w : Rows ι) := (∀ i j, 0 ≤ w i j) ∧ (∑ i, ∑ j, w i j) = 1

theorem UnitTable.simple {w : Rows ι} (hw : UnitTable w) : SimplePrice (asPrice w) := by
  simpa only [UnitTable,SimplePrice,asPrice_entry] using hw

variable {x : Vec ι}
/-- Finite arithmetic on the proposed weights and, only on passing that check,
one ordinary primal solve. Equality here is exact real equality. -/
def checkPrice (O : Oracle) (E : Economy ι) (hx : x ∈ Box) (w : Rows ι) : Bool :=
  if hw : UnitTable w then
    let Y := testPoint O E hx hw.simple
    decide (E.score x (asPrice w) Y.val = 0)
  else false

theorem checkPrice_iff (O : Oracle) (E : Economy ι) (hx : x ∈ Box) (w : Rows ι) :
    E.checkPrice O hx w = true ↔ E.Multiplier x (asPrice w) 0 := by
  unfold checkPrice
  split
  · rename_i hw
    let Y := testPoint O E hx hw.simple
    simp only [decide_eq_true_eq]
    exact test_iff hx hw.simple Y.prop.1 Y.prop.2
  rename_i hw
  exact iff_of_false (by decide) fun h => hw (by simpa only [UnitTable,asPrice_entry] using h.weights)

theorem checkPrice_exists (O : Oracle) (E : Economy ι) (hx : x ∈ Box)
    (hn : ∀ y ∈ Icc 0 x, ¬ ∀ i, E.u x i < E.u y i) :
    ∃ w, E.checkPrice O hx w = true := by
  obtain ⟨p,hp⟩ := multiplier_exists hx hn
  refine ⟨fun i j => p (entry i j),(checkPrice_iff O E hx _).mpr ?_⟩
  rwa [asPrice_eta]

end PublicGoods.Economy
