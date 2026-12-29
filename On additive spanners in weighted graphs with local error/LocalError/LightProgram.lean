import LocalError.LightEstimate

namespace LocalError.Lamp
open SimpleGraph Finset Network Finish Ordered
variable {V : Type} [DecidableEq V] [Fintype V] {N : Network V} [DecidableRel N.G.Adj]
  {vs : List V} {w : Sym2 V → ℚ} {ε : ℚ}

structure Output (V : Type) where
  tree : Edges V
  treeScans : ℕ
  lightScans : ℕ
  history : History V

def compute (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ)
    (x : V) (four : Bool) (ε : ℚ) : Output V :=
  let a := Prim.build G vs w x
  let b := if four then prepare G vs w a.1 (root 3 (Fintype.card V)) else (a.1,0)
  ⟨a.1,a.2,b.2,phase G vs w (tol (if four then 1 else 0) ε) b.1⟩

def Output.edges (o : Output V) := o.history.result.output.edges

def Bound (N : Network V) (four : Bool) (ε : ℝ) (E : Edges V) :=
  if four then
    N.Spans univ E (4+ε) ∧ ∀ U, N.Valid U → N.Connected U →
      N.weight E ^ 3 ≤ (4*Network.factor ε)^3 * (Fintype.card V:ℝ)^2 * N.weight U ^ 3
  else
    N.Spans univ E ε ∧ ∀ U, N.Valid U → N.Connected U →
      N.weight E ≤ linear ε * Fintype.card V * N.weight U

theorem output (hv : ∀ v, v ∈ vs) (hdv : vs.Nodup) (hw : ∀ e, (w e : ℝ) = N.w e)
    (conn : ∀ x y, Nonempty (N.G.Walk x y)) (x : V) (four : Bool) (he : 0 < (ε:ℝ)) :
    let o := Lamp.compute N.G vs w x four ε
    Prim.Minimum N o.tree ∧ Bound N four ε o.edges := by
  let _ : Nonempty V := ⟨x⟩
  let T := (Prim.build N.G vs w x).1
  have ht' := (Prim.build_spec hv hdv hw conn x).1
  refine ⟨ht',?_⟩
  obtain ⟨hvT,ht,hm⟩ := ht'
  cases four with
  | false =>
    have seed (g : ℝ) (_ : 0 ≤ g) (_ : Fintype.card V*g = N.weight T) :
        N.Valid T ∧ T ⊆ T ∧ N.weight T ≤ (1+(Fintype.card V:ℝ))*N.weight T ∧
          N.Rich T (N.mass T g) (N.weight T) ((1:ℕ)*g) 0 := by
      refine ⟨hvT,Subset.rfl,?_,by simpa using N.richZero T g⟩
      rw [add_mul,one_mul]
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) (N.weight_nn T))
    obtain ⟨hs,hc⟩ := estimate hv hw ht he le_rfl zero_le_one
      1 (Fintype.card V) (by decide) Fintype.card_pos (by simp) 0 (by simp) 4 (Or.inr ⟨rfl,rfl⟩) seed
    simp only [mul_zero,zero_add] at hs
    rw [show ((4:ℕ):ℝ) = 4 by norm_num] at hc
    exact ⟨hs,fun U _ hu => hc.trans (mul_le_mul_of_nonneg_left (hm U hu)
      (mul_nonneg (linear_pos he).le (Nat.cast_nonneg _)))⟩
  | true =>
    let d := root 3 (Fintype.card V)
    obtain ⟨hd,_,hn,hu⟩ := root_spec (by decide : 0 < 3) (Fintype.card_pos (α := V))
    have seed (g : ℝ) (hg : 0 ≤ g) (eq : Fintype.card V*g = N.weight T) :=
      prepare_spec hv hdv hw ht hvT hg eq (Nat.cast_pos.mpr Fintype.card_pos) d
    obtain ⟨hs,hc⟩ := estimate hv hw ht he zero_le_one le_rfl
      d (d^2) hd (show 0 < d^2 by positivity) (by rw [show d*d^2=d^3 by ring]; exact hn)
      1 (by simp) (Network.depth ε) (Or.inl rfl) seed
    rw [mul_one] at hs
    refine ⟨hs,?_⟩
    intro U _ hu'
    have hfac := factor_pos he
    have hweight := N.weight_nn U
    have hd' : (d:ℝ)^3 ≤ 2^3 * (Fintype.card V:ℝ) := by exact_mod_cast hu
    rw [Nat.cast_pow] at hc
    calc
      _ ≤ (Network.factor ε * (d:ℝ)^2 * N.weight U)^3 := by
        exact pow_le_pow_left₀ (N.weight_nn _)
          (hc.trans (mul_le_mul_of_nonneg_left (hm U hu') (by positivity))) _
      _ = (Network.factor ε * N.weight U)^3 * ((d:ℝ)^3)^2 := by ring
      _ ≤ (Network.factor ε * N.weight U)^3 * (2^3*(Fintype.card V:ℝ))^2 := by gcongr
      _ = _ := by ring
end LocalError.Lamp
