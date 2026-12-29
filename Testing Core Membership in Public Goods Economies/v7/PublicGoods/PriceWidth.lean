import PublicGoods.PriceJob
set_option autoImplicit false
namespace PublicGoods.Exact.Bits
variable {n d k b c h m : ℕ}
def priceWidth (n b c : ℕ) := b + evalWidth n b c + 1 + b + c + c + 1
def matrixWidth (m h : ℕ) := m*(h+0+1)

theorem price_width {D : Data n k} {x : QV n}
    (hd : ∀ i l, Sized b (D i l)) (hx : ∀ i, Small c (x i)) (ids : List (Fin n)) :
    light (priceJob D ids x) (priceWidth n b c) ∧
      (priceJob D ids x).length ≤ ids.length*(k+1) + ids.length*ids.length := by
  constructor
  · rw [light,priceJob,tagged,List.forall_mem_map,grid_all]
    constructor
    · intro i l
      refine ⟨Small.one _,((hd i l).1.sub (pay_width hd hx i)).mono
        (by unfold priceWidth; omega),fun j => ?_⟩
      simp only [diagTag,lane,scaled,Row.shift]
      split
      · exact (((hd i l).2 _).mul (hx _)).mono (by unfold priceWidth; omega)
      exact Small.zero _
    intro i j _
    refine ⟨Small.one _,Small.zero _,fun l => ?_⟩
    have hv (r : Fin (n*n)) : Small c (if l = r then x j else 0) := by
      split
      · exact hx j
      exact Small.zero _
    exact ((hv _).sub (hv _)).mono (by unfold priceWidth; omega)
  rw [priceJob,tagged,List.length_map]
  exact grid_size _ _ _

theorem decode_width (D : Data n k) (ids : List (Fin n)) (x : QV n)
    (t : Ticket (priceJob D ids x)) (ht : ∀ i, Small h (t.w i))
    (hm : (priceJob D ids x).length ≤ m) (i j : Fin n) :
    Small (matrixWidth m h) (decode (grid D ids x) t i j) := by
  have a (u v : Fin n) : Small 0 (atom u v i j) := by
    unfold atom
    split
    · exact Small.one _
    exact Small.zero _
  have he : ∀ r ∈ grid D ids x, Small 0 (r.tag i j) := by
    rw [grid_all]
    exact ⟨fun u _ => a u u,fun u v _ => a u v⟩
  have hs (s : Id (priceJob D ids x)) := he (source _ s) (List.get_mem _ _)
  exact (Small.sum _ fun s => (ht s).mul (hs s)).mono (Nat.mul_le_mul_right _ hm)

end PublicGoods.Exact.Bits
