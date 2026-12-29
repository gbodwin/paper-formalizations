import Source.Prefix
noncomputable section
namespace Directed.Source
open Finset Witness
open scoped Classical
variable {I J V : Type} {m h : ℕ} {B : Cells I m}
    {b : Fin m → V} {d : J → V → ℝ} {tag : I → J}
    {S : Finset (Link m)} {τ ε : ℝ} {M : Fin m → Finset (Fin m)} {R : V → V → Prop}
    {Q : Finset I} {a : V}

theorem congestion [Fintype J] (d : J → V → ℝ) (inj : Set.InjOn tag ↑Q) (x y : V) :
    ∑ i ∈ Q, gain (d (tag i)) x y ≤ value d x y := by
  have e : ∑ j ∈ Q.image tag, gain (d j) x y = ∑ i ∈ Q, gain (d (tag i)) x y :=
    sum_image inj
  rw [← e]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => le_max_left ..)

theorem canonical (s : Shortcuts R b S M) (z : stopped (allowed b d tag S τ) B)
    {i : I} {x y : Fin m} (hy : (i,y) ∈ B) (l : x ≤ y) (a : V) :
    d (tag i) (b y) - d (tag i) a ≤
      gain (d (tag i)) a (b x) + (∑ u ∈ M x, gain (d (tag i)) (b x) (b u)) + τ := by
  obtain ⟨w,hw,_,r⟩ := s.hop x y (s.order _ _ l)
  have u : d (tag i) (b x)-d (tag i) a ≤ gain (d (tag i)) a (b x) := le_max_right .. 
  have v : d (tag i) (b w) - d (tag i) (b x) ≤ ∑ t ∈ M x, gain (d (tag i)) (b x) (b t) :=
    (le_max_right ..).trans (single_le_sum (f:=fun t => gain (d (tag i)) (b x) (b t))
      (fun _ _ => le_max_left ..) hw)
  have p : d (tag i) (b y)-d (tag i) (b w) < τ :=
    lt_of_le_of_lt (le_max_right ..) (quiet z hy r (.inr rfl))
  linarith

variable [Fintype J] [DecidableEq V]

theorem lemma23 (s : Shortcuts R b S M) (z : stopped (allowed b d tag S τ) B)
    {q : I → Tile V h} (g : ∀ i, Good R (d (tag i)) ε (q i))
    (dis : ∀ i j, tag i = tag j → ∀ u ∈ (q i).used, u ∈ (q j).used → i=j)
    (inc : ∀ x ∈ B, b x.2 ∈ (q x.1).tails)
    (p : Q.Nonempty) (u : ∀ i ∈ Q, a ∈ (q i).heads ∧ ∃ x, (i,x) ∈ B)
    (D : ℕ) (depth : ∀ x, (M x).card ≤ D) :
    ∃ v w, R v w ∧ (Q.card:ℝ)*(h*ε-τ) ≤ (1+(D:ℝ))*value d v w := by
  obtain ⟨j,hj⟩ := p
  obtain ⟨x0,_⟩ := (u j hj).2
  have exists_x (i : I) : ∃ x, i ∈ Q → (i,x) ∈ B := by
    by_cases k : i ∈ Q
    · obtain ⟨x,t⟩ := (u i k).2
      exact ⟨x,fun _ => t⟩
    exact ⟨x0,fun y => False.elim (k y)⟩
  choose f hf using exists_x
  obtain ⟨j,hj,least⟩ := exists_min_image Q f ⟨j,hj⟩
  let x := f j
  have inj : Set.InjOn tag ↑Q := fun i hi j hj e =>
    dis i j e a ((g i).head_mem (u i hi).1) ((g j).head_mem (u j hj).1)
  have gap (i : I) (hi : i ∈ Q) :
      R a (b (f i)) ∧ h*ε ≤ d (tag i) (b (f i)) - d (tag i) a := by
    obtain ⟨l,_,hl⟩ := mem_image.mp (u i hi).1
    obtain ⟨r,_,hr⟩ := mem_image.mp (inc _ (hf i hi))
    change (q i).back r = b (f i) at hr
    rw [← hl,← hr]
    exact ⟨(g i).across _ _,(g i).gap _ _⟩
  let t := fun z : Fin m => value d (b x) (b z)
  -- Restrict to pivots with a legal first edge when the shortcut map is not minimal.
  let F := (M x).filter fun y => (x,y) ∈ S
  have ee (i : I) (hi : i ∈ Q) :
      h*ε-τ ≤ gain (d (tag i)) a (b x) + ∑ z ∈ F, gain (d (tag i)) (b x) (b z) := by
    have s' : Shortcuts R b S (fun r => (M r).filter fun y => (r,y) ∈ S) := by
      refine ⟨s.inj,s.order,s.edges,fun r t h => ?_⟩
      obtain ⟨z,hz,k,l⟩ := s.hop r t h
      exact ⟨z,mem_filter.mpr ⟨hz,k⟩,k,l⟩
    exact sub_le_iff_le_add.mpr ((gap i hi).2.trans (canonical s' z (hf i hi) (least i hi) a))
  have fn : F.Nonempty := by
    obtain ⟨z,p,e,_⟩ := s.hop x x (s.order _ _ le_rfl)
    exact ⟨z,mem_filter.mpr ⟨p,e⟩⟩
  obtain ⟨y,hy,high⟩ := exists_max_image F t fn
  let w := max (value d a (b x)) (t y)
  have nn : 0 ≤ w := (sum_nonneg (fun _ _ => le_max_left ..)).trans (le_max_left ..)
  have cost : (Q.card:ℝ)*(h*ε-τ) ≤ (1+(D:ℝ))*w := by
    have hsum := sum_le_sum ee
    rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_comm (s:=Q) (t:=F)] at hsum
    apply hsum.trans
    rw [add_mul,one_mul]
    refine add_le_add ((congestion d inj _ _).trans (le_max_left ..)) ?_
    calc
      _ ≤ ∑ _ ∈ F, w := sum_le_sum fun r hr =>
        (congestion d inj _ _).trans ((high r hr).trans (le_max_right ..))
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_filter_le ..).trans (depth x))) nn
  rcases le_total (t y) (value d a (b x)) with l|l
  · exact ⟨a,b x,(gap j hj).1,by rwa [show w=_ from max_eq_left l] at cost⟩
  exact ⟨b x,b y,s.edges _ (mem_filter.mp hy).2,by rwa [show w=_ from max_eq_right l] at cost⟩
end Directed.Source
