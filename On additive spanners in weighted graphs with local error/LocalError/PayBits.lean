import LocalError.AllCosts
namespace LocalError.TwoDP

theorem Fits.mul {a b : ℕ} {x y : ℚ} (hx : Fits a x) (hy : Fits b y) :
    Fits (a+b) (x*y) := by
  have h := mul_nonneg hx.1 hy.1
  have hx' := hx.2.1
  have hy' := hy.2.1
  unfold Fits
  rw [Rat.num_mul,Rat.den_mul,pow_add]
  refine ⟨Int.ediv_nonneg h (by positivity),(Int.ediv_le_self _ h).trans
    (mul_le_mul hx' hy' hy.1 (by positivity)),?_⟩
  apply le_trans (Int.ofNat_le.mpr (Nat.div_le_self _ _))
  rw [Int.natCast_mul]
  exact mul_le_mul hx.2.2 hy.2.2 (by positivity) (by positivity)

theorem natural (n : ℕ) : Fits n n := by
  have h : (1:ℤ) ≤ 2^n := one_le_pow₀ (by decide)
  have h' : (n:ℤ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self.le : n ≤ 2^n)
  simp [Fits,h,h']

end LocalError.TwoDP
namespace LocalError.Meter
open SimpleGraph Ordered TwoDP DP Finset
variable {n b : ℕ} {L : Table n} {x y : Fin n} {w : Sym2 (Fin n) → ℚ}

def lengthBits (n b : ℕ) := (b+1)*n

theorem path_bits (h : ∀ z ∈ L, Fits b z.2) (r : (graph L).Walk x y)
    (hr : r.length ≤ n-1) :
    Fits b (Ordered.top (weight L) r) ∧ Fits (lengthBits n b) (price (weight L) r) ∧
    ∀ l : List ℚ, l.Sublist (r.edges.map (weight L)) → Fits (lengthBits n b) l.sum := by
  have aux (l : List ℚ) (hs : l.Sublist (r.edges.map (weight L))) :
      Fits (lengthBits n b) l.sum := by
    apply (sum_bound (b := b) ?_).mono
    · apply Nat.mul_le_mul_left
      exact hs.length_le.trans (by simpa using hr.trans (Nat.sub_le n 1))
    intro a ha
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp (hs.subset ha)
    exact weight_bound L h e
  exact ⟨top_bound (weight_bound L h) r,aux _ (List.Sublist.refl _),aux⟩

theorem dp_bits (h : ∀ z ∈ L, Fits b z.2) (hc : clean L = true)
    {H : Finset (Sym2 (Fin n))} {k u i : ℕ} (hi : i ≤ k) (hu : u+1 ≤ n-1)
    {r : (graph L).Walk x y}
    (hm : r ∈ options H (List.finRange n)
      (DP.sweep (graph L) (List.finRange n) (weight L) H y k u).rows x i) :
    Fits (lengthBits n b) (price (weight L) r) ∧
    ∀ l : List ℚ, l.Sublist (r.edges.map (weight L)) → Fits (lengthBits n b) l.sum := by
  let _ : DecidableRel (model L hc).G.Adj := inferInstanceAs (DecidableRel (graph L).Adj)
  exact (path_bits h r ((offer (N := model L hc) (w := weight L) (H := H) (h := u)
    (s := x) (t := y) List.mem_finRange hi hm).trans hu)).2

theorem cap_bits (h : ∀ z ∈ L, Fits b z.2)
    {T : Finset (Sym2 (Fin n))} (hs : T.card ≤ n) {d : ℕ} (hd : d ≤ n)
    (e : Sym2 (Fin n)) :
    Fits (n+b) ((n:ℚ)*weight L e) ∧
    Fits (n+lengthBits n b) ((d:ℚ)*(∑ a ∈ T, weight L a)) := by
  have ht : Fits (lengthBits n b) (∑ a ∈ T, weight L a) := by
    have aux (A : Finset (Sym2 (Fin n))) : Fits ((b+1)*A.card) (∑ a ∈ A, weight L a) := by
      induction A using Finset.induction_on with
      | empty => rw [sum_empty];exact fits_zero _
      | @insert u A hu ih =>
        rw [card_insert_of_notMem hu,sum_insert hu,Nat.mul_succ,← Nat.add_assoc,
          Nat.add_comm ((b+1)*A.card) b]
        exact (weight_bound L h u).add ih
    exact (aux T).mono (Nat.mul_le_mul_left _ hs)
  exact ⟨(natural n).mul (weight_bound L h e),((natural d).mono hd).mul ht⟩
end LocalError.Meter
