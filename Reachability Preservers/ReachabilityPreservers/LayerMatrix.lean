import ReachabilityPreservers.LayerColumns
namespace ReachabilityPreservers.Network.Layer
open Finset
variable {V : Type*} [LinearOrder V] [Fintype V] {G Q : Graph V} {d : ℕ}

def represents (x : Column G Q d → ℚ) (y : Table V) :=
  ∀ i ∈ vars G Q d, read x i = y i

theorem copy (G Q : Graph V) (d : ℕ) (y : Table V) :
    represents (G := G) (Q := Q) (d := d) (fun j => y j.val) y :=
  fun _ h => by simp [read,h]

theorem own (x : Column G Q d → ℚ) : represents x (read x) := fun _ _ => rfl

variable (x : Column G Q d → ℚ)
theorem negative (f : Column G Q d → ℤ) : Short.val (fun i => -f i) x = -Short.val f x := by
  simp [Short.val,neg_mul,sum_neg_distrib]

theorem times (f : Column G Q d → ℤ) :
    Short.val (fun i => 2*f i) x = 2*Short.val f x := by
  simp [Short.val,mul_assoc,mul_sum]

theorem eq_tag (t : Tag V) :
    Short.val (linear t) x + shift Q t = constraint G Q d t (read x) := by
  cases t with
  | half =>
    have h := sums x Q (fun p => unit (.val p))
    simp only [atom] at h
    simp only [linear,shift,constraint,total,times,h,Int.cast_neg,Int.cast_natCast,sub_eq_add_neg]
  | unit p =>
    simp only [linear,shift,constraint,upper,negative,atom,Int.cast_one]
    ring
  | cost k =>
    have h := sums x (range d) (fun i => useArc k.1 i k.2)
    simp only [arc] at h
    simp only [linear,shift,constraint,budget,Int.cast_zero,add_zero,diff,atom,h]
  | supply k => simp [linear,shift,constraint,conserved]
  | demand k => simp [linear,shift,constraint,negative,conserved]

variable {x} {y : Table V}
theorem columns (h : represents x y) (v : Column G Q d) :
    (matrix G Q d).slack (.inl v) x = y v.val := by
  change Short.val (unit v.val) x + (↑(0:ℤ):ℚ) = y v.val
  rw [atom,Int.cast_zero,add_zero,h _ v.property]

theorem tagged (h : represents x y) (j : Fin (labels G Q d).length) :
    (matrix G Q d).slack (.inr j) x = constraint G Q d ((labels G Q d).get j) y :=
  (eq_tag x _).trans (respect h _ (labels_ok.mp ⟨_,List.get_mem _ j,rfl⟩))

theorem equivalence (h : represents x y) :
    (matrix G Q d).feasible x ↔ Valid G Q d y := by
  rw [← feasible_iff,Run.Problem.feasible,domain_ok,domain_iff]
  constructor
  · intro b
    refine ⟨fun i m => ?_,fun t m => ?_⟩
    · rw [← show _ = y i from columns h ⟨i,m⟩]
      exact b _
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp m
    exact (b (.inr j)).trans (tagged h j).le
  rintro ⟨a,b⟩ (i|j)
  · rw [columns h]
    exact a _ i.property
  rw [tagged h]
  exact b _ (List.get_mem _ j)

theorem price_eq (h : represents x y) :
    Short.val (matrix G Q d).c x = objective G y :=
  (sums x G (fun e => unit (.cap e))).trans
    (sum_congr rfl fun _ m => (atom x _).trans (h _ (cap_mem Q d m)))

theorem nonnegative (x : Column G Q d → ℚ) (h : (matrix G Q d).feasible x) :
    0 ≤ Short.val (matrix G Q d).c x := by
  rw [price_eq (own x)]
  exact sum_nonneg fun _ m => ((equivalence (own x)).mp h).pos _ (cap_mem Q d m)

theorem possible (G Q : Graph V) (d : ℕ) :
    (∃ x, (matrix G Q d).feasible x) ↔ Q.card ≤ 2*(Density.closePairs G Q d).card := by
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨y,k,_⟩ := lower ((equivalence (own x)).mp h)
    exact Cert.can_flow.mp ⟨y,k⟩
  intro e
  obtain ⟨y,b,c,_⟩ := Rounding.integral (Subset.refl G) e
  exact ⟨_,(equivalence (copy G Q d (numerators y))).mpr (lift b c)⟩
end ReachabilityPreservers.Network.Layer
