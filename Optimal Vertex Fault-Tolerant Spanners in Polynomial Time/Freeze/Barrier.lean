import Freeze.Stars
noncomputable section
namespace PolynomialVFT.Freeze.Stars
open SimpleGraph Finset VFTSpanners
attribute [local instance] Classical.propDecidable
variable {r : ℕ} {A h : ℝ} {E : Labels (V r)} {f : V r → ℝ} {x y : V r}

def Bounds (A h : ℝ) (E : Labels (V r)) (f : V r → ℝ) : Prop :=
  ∀ u v, s(u,v) ∈ E → |f v - f u| ≤ cost A h s(u,v)

theorem bound (hf : Bounds A h E f) (p : (edgeGraph E).Walk x y) :
    f y - f x ≤ walkWeight (cost A h) p := by
  induction p with
  | nil => simp
  | @cons u v z a p ih =>
    have he := (le_abs_self _).trans (hf u v ((mem_edgeGraph _ _).mp ((mem_edgeSet _).mpr a)).1)
    rw [walkWeight_cons]
    linarith

theorem enter (hf : Bounds A h E f) (hg : 3*cost A h s(x,y) < f y - f x) :
    test (cost A h) 3 E s(x,y) := by
  rintro ⟨u,v,he,p,_,hp⟩
  norm_num at hp
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hg.not_ge ((bound hf p).trans hp)
  have hh := bound hf p.reverse
  rw [show walkWeight (cost A h) p.reverse = walkWeight (cost A h) p by simp [walkWeight]] at hh
  exact hg.not_ge (hh.trans hp)

theorem orient {u v : V r} (he : s(x,y) = s(u,v))
    (hb : |f v - f u| ≤ cost A h s(u,v)) : |f y - f x| ≤ cost A h s(x,y) := by
  rw [he]
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hb
  rw [abs_sub_comm]
  exact hb

theorem start (a : Scale r A h) (hs : E ⊆ stage 0)
    (s : Bool) (p : P r) (hn : spoke s p ∉ E) : test (cost A h) 3 E (spoke s p) := by
  let g := fun x : V r => if x = endpt s p then 7*A else 0
  refine enter (f:=g) ?_ ?_
  · intro u v huv
    rcases mem.mp (hs huv) with ⟨t,q,he⟩|⟨i,hi,_⟩
    · refine orient he ?_
      have hh : endpt t q ≠ endpt s p := by
        intro h'
        simp [endpt] at h'
        obtain ⟨rfl,rfl⟩ := h'
        exact hn (he ▸ huv)
      have hh' : hub t ≠ endpt s p := by simp [hub,endpt]
      simp only [g,ite_eq_right hh,ite_eq_right hh',sub_self,abs_zero];exact (positive a (spoke t q)).le
    omega
  have gh : g (hub s) = 0 := by simp [g,hub,endpt]
  have gp : g (endpt s p) = 7*A := by simp [g]
  rw [gh,gp]
  change 3*stem A h p < _
  linarith [(span a p).2,a.pos,a.low]

def offset (A h : ℝ) (i : Fin r) (flip : Bool) (p : P r) :=
  if flip = true ∧ p = .inl i then -stem A h p else
  match p with
  | .inl _ => stem A h p
  | .inr _ => -h

def potential (A h : ℝ) (i : Fin r) (flip : Bool) : V r → ℝ
  | (false,none) => 0
  | (true,none) => total A i
  | (false,some p) => offset A h i flip p
  | (true,some p) => total A i - offset A h i flip p

theorem rays (a : Scale r A h) (i : Fin r) (flip s : Bool) (p : P r) :
    |potential A h i flip (endpt s p) - potential A h i flip (hub s)| ≤
      cost A h (spoke s p) := by
  have ht : |offset A h i flip p| = stem A h p := by
    have hh := (span a p).1
    unfold offset
    split
    · rw [abs_neg,abs_of_pos hh]
    cases p with
    | inl j => exact abs_of_pos hh
    | inr j => simp [stem,abs_of_pos a.pos]
  rw [ray]
  cases s <;> simp [endpt,hub,potential,ht]

theorem wires (a : Scale r A h) (i j : Fin r) (flip : Bool)
    (hj : j.val ≤ i.val) (hn : flip = true → j ≠ i) :
    |potential A h i flip (arm true j) - potential A h i flip (arm false j)| ≤
      cost A h (bridge j) := by
  have hh : ¬(flip = true ∧ (Sum.inl j : P r) = .inl i) :=
    fun he => hn he.1 (Sum.inl.inj he.2)
  rw [cross]
  simp only [arm,endpt,potential,offset,ite_eq_right hh,stem,total,wire]
  have hji : (j.val:ℝ) ≤ i.val := by exact_mod_cast hj
  rw [abs_le]
  constructor <;> linarith [lt i,a.wide,Nat.cast_nonneg (α:=ℝ) j.val]

theorem close (a : Scale r A h) (i : Fin r) :
    test (cost A h) 3 (stage i.val) (bridge i) := by
  refine enter (f:=potential A h i true) ?_ ?_
  · intro u v huv
    rcases mem.mp huv with ⟨s,p,he⟩ | ⟨j,hj,he⟩
    · exact orient he (rays a i true s p)
    exact orient he (wires a i j true hj.le (fun _ => by omega))
  change 3*cost A h (bridge i) < _
  rw [cross]
  simp only [arm,endpt,potential,offset,ite_eq_left,and_self,stem,total,wire]
  linarith [lt i,Nat.cast_nonneg (α:=ℝ) i.val]

end PolynomialVFT.Freeze.Stars
