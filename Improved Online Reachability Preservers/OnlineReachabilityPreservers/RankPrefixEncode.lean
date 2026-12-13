import OnlineReachabilityPreservers.RankPrefix

/-! One grid width is used at all vertices. The permutation is part
of the code, so each coordinate uses the same digit across a class. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.RankPrefix
open WindowPair Finset
open RankSchedule (Digit digit height zoom)
variable {p q T L : ℕ} {s : Finset (Fin p)} {a : Fin q → Fin p → ℕ} {b : Fin p → ℕ}

def scale (c : Code q T) := c.2.1.val * T^(2^c.1.val)

def atRank (c : Code q T) (j : Fin q) :=
  c.2.2.2 (c.2.2.1.symm j)

def Fits (s : Finset (Fin p)) (a : Fin q → Fin p → ℕ) (b : Fin p → ℕ)
    (L : ℕ) (c : Code q T) (x : Fin p) :=
  let h := height s L
  let e := scale c
  e ≤ h ∧ ∀ j,
    let g := zoom h e (atRank c j)
    let k := (atRank c j).2.val
    b x/(L*2^e)/g = a j x/(L*2^e)/g + k ∧ (k = 0 → g = 1)

theorem encode (pos : 0 < T) (order : ∀ j, Ordered s (a j) b) (top : ∀ i, b i ≤ rank s i)
    (small : s.card/L < 2^(T^(2^q))) (x : Fin p) :
    ∃ c : Code q T, Fits s a b L c x := by
  let h := height s L
  have short : h < T^(2^q) := Nat.log_lt_of_lt_pow' (by positivity) small
  let d (j) := Nat.log 2 (b x/L - a j x/L)
  obtain ⟨σ,i,ok⟩ := stop (fun j => h-d j) T
  let w := T^(2^i.val)
  have live : 0 < w := pow_pos pos _
  let e := h/w*w
  have small' (j) (le : e ≤ d (σ j)) : h - d (σ j) < room T i.val j.val := by
    apply ok
    have := Nat.lt_mul_div_succ h live
    rw [mul_add,mul_one,mul_comm w] at this
    change h - d (σ j) < w
    unfold e at le
    omega
  have bound (j) : d j ≤ h :=
    Nat.log_mono_right ((Nat.sub_le ..).trans (Nat.div_le_div_right ((top x).trans (rank_le ..))))
  choose f good using fun j => digit (L:=L) (e:=e) (N:=room T i.val j.val)
    (order (σ j) x).1 (bound _) (small' j)
  have width : h/w < T^(2^q - 2^i.val) := by
    apply (Nat.div_lt_iff_lt_mul live).mpr
    unfold w
    rw [← pow_add,Nat.sub_add_cancel (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ i.isLt))]
    exact short
  refine ⟨⟨i,⟨_,width⟩,σ,f⟩,Nat.div_mul_le_self ..,?_⟩
  intro j
  have use := good (σ.symm j)
  rw [Equiv.apply_symm_apply] at use
  exact use

end OnlineReachabilityPreservers.RankPrefix
