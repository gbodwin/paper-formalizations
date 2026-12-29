import Cost.Read
namespace Directed.Serial
open Maker Adaptive Difference Finset
variable {V : Type} [Fintype V] [LinearOrder V] {G : V → V → Prop} [DecidableRel G]
    {K m : ℕ} {a b : ℚ}

def splitAt (K : ℕ) (a : ℚ) : List ℚ → Panel ℚ
 | [] => .leaf a
 | b::t => .split (bars (ticks K b - ticks K a)) (bars (K-ticks K a))
     (.leaf a) (splitAt K b t)

theorem interval {l : List ℚ} (hk : 0 < K) (hm : K ≤ m)
    (ha : 0 ≤ a) (ua : a < 1) (ga : Whole K a)
    (g : ∀ x ∈ l, Whole K x) (u : ∀ x ∈ l, x < 1)
    (o : (a::l).Pairwise (· < ·)) :
    bounded m (splitAt K a l) ∧ decode (splitAt K a l) = divide a l := by
  induction l generalizing a with
  | nil => exact ⟨trivial,rfl⟩
  | cons b t ih =>
    have ab := (List.pairwise_cons.mp o).1 b (by simp)
    have hb := ha.trans ab.le
    have ub := u b (by simp)
    have gb := g b (by simp)
    obtain ⟨v,r⟩ := ih hb ub gb (fun x hx => g x (by simp [hx])) (fun x hx => u x (by simp [hx]))
      (List.pairwise_cons.mp o).2
    have p : (0:ℚ) < K := by positivity
    have ea := exact_ticks ga ha
    have eb := exact_ticks gb hb
    have lt : ticks K a < ticks K b := by
      apply (Nat.cast_lt (α:=ℚ)).mp
      rw [ea,eb]; gcongr
    have top : ticks K b < K := by
      apply (Nat.cast_lt (α:=ℚ)).mp
      rw [eb]; simpa using mul_lt_mul_of_pos_right ub p
    simp only [splitAt,decode,bounded,bars_len,divide,r]
    refine ⟨⟨by omega,by omega,by omega,trivial,v⟩,?_⟩
    rw [Nat.cast_sub lt.le,Nat.cast_sub (lt.trans top).le,ea,eb,← sub_mul,
        show (K:ℚ)-a*K=(1-a)*K by ring,mul_div_mul_right _ _ p.ne']

def level (K : ℕ) (u f : V → ℚ) := splitAt K 0 ((points u f).sort (· ≤ ·))

theorem level_spec {w : V → ℚ} {i : V} (hk : 0 < K) (hm : K ≤ m)
    (pos : ∀ x, 0 ≤ w x) (g : ∀ x, Whole K (w x)) :
    let f := Program.metric G w i
    bounded m (level K w f) ∧ decode (level K w f) = Maker.sampler w f := by
  intro f
  let S := points w f
  have ok (x) (h : x ∈ S.sort (· ≤ ·)) := mem_filter.mp ((mem_sort _).mp h : x ∈ S)
  have grid (x) : Whole K (f x) := by
    unfold f
    rcases Program.metric_spec G pos i x with e|⟨T,_,e⟩
    · rw [e]; exact Whole.one
    rw [e]
    exact Whole.sum T (fun j _ => g j)
  apply interval hk hm le_rfl zero_lt_one Whole.zero _ (fun x h => (ok x h).2.2)
    (List.pairwise_cons.mpr ⟨fun x hx => (ok x hx).2.1,S.sortedLT_sort.pairwise⟩)
  intro x hx
  rcases mem_union.mp (ok x hx).1 with h|h
  · obtain ⟨j,_,rfl⟩ := mem_image.mp h; exact grid j
  obtain ⟨j,_,rfl⟩ := mem_image.mp h
  exact (grid j).add (g j)
end Directed.Serial
