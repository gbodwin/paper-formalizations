import Models
noncomputable section
set_option autoImplicit false
namespace BBW.Extra
open Pad Cycles
variable {V : Type} {E : V → V → Prop} {g h : Weight V} {x y : V} {a b : ℝ}

theorem transferUnique [Fintype V] {p : Path E x y}
    (u : UniqueApprox a g p) (s : TwoSided E g h b a) (hb : 1 ≤ b) (ph : Positive E h) :
    UniqueApprox b h p := by
  have keep : OneSided E g h a := fun _ _ q sh =>
    s q (approxMono q ph hb ((approx_one _ _).mpr sh))
  exact ⟨u.keep keep,fun q aq => u.2 q (s q aq)⟩

theorem strictPath [Fintype V] {p : Path E x y} (u : UniqueApprox a g p)
    (s : OneSided E g h a) (q : Path E x y) (ne : p ≠ q) : p.val.cost h < q.val.cost h := by
  by_contra! le
  exact ne (u.2 q (s q (fun t => le.trans (u.keep s t))))

theorem normalize {m M z : ℝ} (pg : Positive E g) (ph : Positive E h)
    (lo : Least E h m) (hi : Greatest E h M) (r : z = M/m) (s : TwoSided E g h b a) :
    let k : Weight V := fun u v => h u v / m
    Least E k 1 ∧ Aspect E k z ∧ TwoSided E g k b a ∧ Positive E g := by
  obtain ⟨⟨x,y,e,rfl⟩,low⟩ := lo
  obtain ⟨⟨v,w,f,rfl⟩,high⟩ := hi
  have hp := ph e
  have l : Least E (fun i j => h i j / h x y) 1 :=
    ⟨⟨x,y,e,div_self hp.ne'⟩,fun _ _ t => (one_le_div hp).mpr (low t)⟩
  refine ⟨l,⟨fun _ _ t => div_pos (ph t) hp,1,h v w / h x y,l,
    ⟨⟨v,w,f,rfl⟩,fun _ _ t => div_le_div_of_nonneg_right (high t) hp.le⟩,by rwa [div_one]⟩,?_,pg⟩
  intro i j p ap
  apply s p
  intro q
  have t := ap q
  rw [rescale_cost,rescale_cost,← mul_div_assoc] at t
  exact (div_le_div_iff_of_pos_right hp).mp t

theorem strictDoubles {N k : ℕ} {S : Pattern k} {und : Prop} {i j : Level N}
    (hk : 0 < k) (step : Next i j) {w z : Weight (Node N k)}
    (un : ∀ a', UniqueApprox a z (blue S und step a'))
    (s : OneSided (Edge S und) z w a) : 2 * total S w j < total S w i := by
  let X (a : Fin k) := w (i,a) (j,S.c a)
  let A (a : Fin k) := w (i,a) (i,S.r a)
  let B (a : Fin k) := w (j,a) (j,S.r a)
  have point (t : Fin k) :
      X t + (B (S.c t) + B (S.r (S.c t))) < A t + X (S.r t) := by
    have ne : blue S und step t ≠ red S und step t := by
      intro eq
      have p := congrArg (fun l => l.val.nodes.length) eq
      simp [blue,red,Walk.nodes] at p
    have l := strictPath (un t) s _ ne
    simpa only [blue,red,Walk.cost,add_zero,X,A,B,S.shift] using l
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  have t := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => point i)
  simp only [Finset.sum_add_distrib] at t
  have perm : (∑ a, B (S.r (S.c a))) = ∑ a, B a := Equiv.sum_comp (S.c.trans S.r) B
  rw [Equiv.sum_comp S.c B,perm,Equiv.sum_comp S.r X] at t
  change 2 * (∑ a, B a) < ∑ a, A a
  linarith

theorem averageStep {cost length weight steps : ℝ}
    (l : 0 < length) (gt : steps * weight < cost) :
    steps / length * weight < cost / length := by
  rw [div_mul_eq_mul_div]
  exact (div_lt_div_iff_of_pos_right l).mpr gt

theorem halving {n k m : ℕ} (vertices : m ≤ n*n)
    (remaining : 1 ≤ m / 2^k) : 2^k ≤ n*n := by
  have h := (Nat.le_div_iff_mul_le (by positivity : 0 < (2:ℕ)^k)).mp remaining
  simpa using h.trans vertices

theorem fixedGrowth {n k c : ℕ} (steps : 2^k ≤ n*n) : (2^c)^k ≤ (n*n)^c := by
  rw [← pow_mul,Nat.mul_comm, pow_mul]
  exact Nat.pow_le_pow_left steps c
end BBW.Extra

namespace BBW.Cycles.Directed
variable {N : ℕ} {i j : Level N}
def charged (d : ℝ) (x y : Node N 3) := if x.1 = y.1 then t 1 x.1 else d

theorem uniform (d : ℝ) {u v : Node N 3} (p : Walk D u v) :
    p.cost (charged d) = p.cost (free 1) + ((v.1.val : ℝ) - u.1.val) * d := by
  induction p with
  | nil => simp [Walk.cost]
  | @cons x y z e q ih =>
    rw [Walk.cost,Walk.cost,ih]
    rcases e with (⟨he,_⟩ | ⟨he,_⟩) | ⟨h,_⟩
    · simp [charged,free,he]; ring
    · have ne : x.1 ≠ y.1 := by
        intro eq; unfold Next at he; rw [eq] at he; omega
      unfold Next at he
      simp [charged,free,ne,he]; ring
    · contradiction

theorem footnote6 (d : ℝ) (hd : 0 < d) :
    Positive (@D N) (charged d) ∧ Preserves (@D N) (free 1) (charged d) ∧
      Preserves (@D N) (charged d) (free 1) := by
  refine ⟨?_,?_,?_⟩
  · intro x y _
    unfold charged; split
    · exact lt_of_lt_of_le zero_lt_one (tge le_rfl _)
    exact hd
  · intro x y p s q
    simpa only [uniform,add_le_add_iff_right] using s q
  · intro x y p s q
    simpa only [uniform,add_le_add_iff_right] using s q
end BBW.Cycles.Directed
