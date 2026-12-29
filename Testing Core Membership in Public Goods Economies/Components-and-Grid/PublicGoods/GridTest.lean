import PublicGoods.Crossing
set_option autoImplicit false
open Set
namespace PublicGoods.Grid
open Economy
variable {ι : Type} [Fintype ι]
abbrev Probe (ι : Type) := (ι → ℕ) → ι → Bool

/-- A true bit certifies a strict gain. A false bit permits slack τ. -/
def Accurate (E : Economy ι) (a : Vec ι) (k : ℕ) (τ : ℝ) (q : Probe ι) :=
  ∀ d, (∀ i, d i ≤ k) → ∀ i,
    (q d i = true → E.u a i < E.u (grid k d) i) ∧
    (q d i = false → E.u (grid k d) i ≤ E.u a i + τ)

def Sound (E : Economy ι) (a : Vec ι) (k : ℕ) (ε : ℝ) : Option (ι → ℕ) → Prop
  | none => ¬ E.Far a ε
  | some d => E.Blocks a {i | 0 < d i} (grid k d)

def candidates (d : ι → ℕ) (v : ι → Bool) :=
  Finset.univ.filter (fun i => 0 < d i ∧ v i = false)

variable [LinearOrder ι]

/-- Each nonempty step uses one reply vector. Return rounds and optional
blocking grid levels. Fuel zero is unreachable under the initial budget. -/
def run (q : Probe ι) : ℕ → (ι → ℕ) → ℕ × Option (ι → ℕ)
  | 0, _ => (0,none)
  | fuel+1, d =>
    let v := q d
    let c := candidates d v
    if h : c.Nonempty then
      let i := c.min' h
      let next := run q fuel (fun j => if j = i then d j - 1 else d j)
      (next.1+1,next.2)
    else if (Finset.univ.filter (fun i => 0 < d i)).Nonempty then (1,some d) else (1,none)

def decideGap (q : Probe ι) (k : ℕ) :=
  run q (Fintype.card ι * k + 1) (fun _ => k)

variable {E : Economy ι} {a : Vec ι} {q : Probe ι} {k : ℕ} {ε δ : ℝ}

theorem run_spec (hq : Accurate E a k (ε-δ) q) (hk : 0 < k)
    (hd : 0 < δ) (hu : δ ≤ 1) (he : 1/(k:ℝ) ≤ δ)
    (fuel : ℕ) (d : ι → ℕ) (hlim : ∀ i, d i ≤ k)
    (hg : Guard E a ε δ (grid k d)) (hf : (∑ i, d i) < fuel) :
    (run q fuel d).1 ≤ fuel ∧ Sound E a k ε (run q fuel d).2 := by
  induction fuel generalizing d with
  | zero => omega
  | succ fuel ih =>
    have hx := grid_box hk hlim
    rw [run]
    dsimp only
    split
    · rename_i hs
      let i := (candidates d (q d)).min' hs
      obtain ⟨hi,hb⟩ : 0 < d i ∧ q d i = false :=
        (Finset.mem_filter.mp (Finset.min'_mem _ hs)).2
      let y := fun j => if j = i then d j - 1 else d j
      have hy : ∀ j, y j ≤ k := by
        intro j; unfold y;split
        · exact (Nat.sub_le _ _).trans (hlim j)
        exact hlim j
      have hys : y = down d i := by
        ext j
        by_cases hj : j = i <;> simp [down,y,hj]
      have hit : grid k y i = grid k d i - 1/k := by
        simp [grid,y,Nat.cast_sub hi,sub_div]
      have hc : Guard E a ε δ (grid k y) := by
        apply update hx (grid_box hk hy) hg i hd hu
        · rw [hit,sub_sub_cancel]; exact he
        · intro j hj; simp [grid,y,hj]
        exact (hq d hlim i).2 hb
      have hsi : (∑ j, y j) < fuel := by rw [hys];have := down_sum d i hi;omega
      have hh := ih y hy hc hsi
      exact ⟨Nat.succ_le_succ hh.1,hh.2⟩
    rename_i hs
    split
    · rename_i hn
      obtain ⟨j,hj⟩ := hn
      refine ⟨by simp,⟨j,(Finset.mem_filter.mp hj).2⟩,hx,?_,?_⟩
      · intro i hi
        have hz : d i = 0 := Nat.eq_zero_of_not_pos hi
        simp [grid,hz]
      intro i hi
      apply (hq d hlim i).1
      cases ht : q d i
      · exact (hs ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,ht⟩⟩).elim
      rfl
    rename_i hn
    refine ⟨by simp,?_⟩
    rintro ⟨C,b,hc,hb,hb',hu'⟩
    obtain ⟨i,hi⟩ := hc
    have hh := (hg C b ⟨i,hi⟩ hb hb' hu').2 i hi
    have hz : d i = 0 := Nat.eq_zero_of_not_pos fun hl =>
      hn ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩⟩
    simp [grid,hz] at hh

theorem decide_spec (hq : Accurate E a k (ε-δ) q) (hk : 0 < k)
    (hd : 0 < δ) (hu : δ ≤ 1) (he : 1/(k:ℝ) ≤ δ) :
    (decideGap q k).1 ≤ Fintype.card ι * k + 1 ∧ Sound E a k ε (decideGap q k).2 := by
  apply run_spec hq hk hd hu he _ _ (fun _ => le_refl _)
  · have heq : grid k (fun _ : ι => k) = 1 := by ext; simp [grid,hk.ne']
    rw [heq];exact initial E a ε hd
  simp
end PublicGoods.Grid
