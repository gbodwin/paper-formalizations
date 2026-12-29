import MLWAS.CubeProgress
namespace MLWAS.Continuous.Cube
open Finset
noncomputable section
open scoped Classical
open Repair (hits bits imageOf avoids smallSets small_count small_mem pow_bits avoid_card
  hits_le in_avoid repeat_bound union_bound hubBits sample_size sample_sub Weights)
variable {V : Type} {G : Continuous.Graph V} {H F K : Edges V} {x y z : V}
  {S : Finset V} {d t i j : ℝ} {a b k c N : ℕ} {D : Trip G}

variable [Fintype V] {w : Weights V} {g : ℕ} {p : Size V}

def hubs (G : Continuous.Graph V) (p : Size V) :=
  (choose_hubs G ∅ p.pos (U := p.k*p.k) (by rw [← mul_assoc]; exact p.cube) p.k p.pos).choose

def smallPart (G : Continuous.Graph V) (p : Size V) (S : Finset V) :=
  attachAll G ∅ (active G S) (hubs G p) p.k

theorem smallPart_size (G : Continuous.Graph V) (p : Size V) (S : Finset V) :
    (smallPart G p S).card ≤ 4*hubBits V*(p.k*p.k)*(active G S).card := by
  have a : (hubs G p).card*p.k ≤ hubBits V*(2*(p.k*p.k)) :=
    (choose_hubs G ∅ p.pos (U := p.k*p.k) (by rw [← mul_assoc]; exact p.cube) p.k p.pos).choose_spec.1
  apply attach_card.trans
  convert Nat.mul_le_mul_right (2*(active G S).card) a using 1 <;> ring

theorem smallPart_miss (hx : D.x ∈ S) (hy : D.y ∈ S) (m : Miss (smallPart G p S) D) :
    (short D p.k).card ≤ p.k*p.k := by
  by_contra! high
  have ne : D.x ≠ D.y := by
    intro e
    apply m
    rw [e]
    exact ⟨0,by have := nonneg Subset.rfl D.path; have := G.pos; unfold limit; linarith,.nil _⟩
  have a : D.x ∈ active G S := mem_filter.mpr ⟨hx,_,hy,Ne.symm ne,_,D.path⟩
  have b : D.y ∈ active G S := mem_filter.mpr ⟨hy,_,hx,ne,_,D.path.rev⟩
  have r : short D p.k ∈ tasks G ∅ p.k p.k := by
    obtain ⟨e,he,eq⟩ := mem_image.mp (trip_mem D)
    exact mem_filter.mpr ⟨mem_image.mpr ⟨e,he,by rw [eq]; rfl⟩,high.le⟩
  obtain ⟨z,hz,hc⟩ := (choose_hubs G ∅ p.pos (U := p.k*p.k)
    (by rw [← mul_assoc]; exact p.cube) p.k p.pos).choose_spec.2 _ r
  obtain ⟨i,live,cheap⟩ := (mem_filter.mp hc).2
  unfold total left right at cheap
  have sub : attachAll G ∅ (active G S) (hubs G p) p.k ⊆ smallPart G p S := Subset.rfl
  obtain ⟨_,u,q⟩ := route (empty_subset _) (empty_subset _) sub a hz live.left (by omega)
  obtain ⟨_,v,r⟩ := route (empty_subset _) (empty_subset _) sub b hz live.right (by omega)
  exact m ⟨_,by linarith,q.append r.rev⟩

def bigPart (G : Continuous.Graph V) (p : Size V) (w : Weights V) (g : ℕ) :=
  if h : 0 < mass G w then grow G (pick G w) p.pos g h else ∅

def finish (G : Continuous.Graph V) (H : Edges V) (S : Finset V) (p : Size V)
    (w : Weights V) (g : ℕ) := H ∪ smallPart G p S ∪ bigPart G p w g

theorem finish_sub (s : H ⊆ G.E) : finish G H S p w g ⊆ G.E := by
  apply union_subset (union_subset s attach_sub)
  unfold bigPart
  split
  · exact grow_sub ..
  · exact empty_subset _

theorem finish_size (G : Continuous.Graph V) (H : Edges V) (S : Finset V) (p : Size V)
    (w : Weights V) (g : ℕ) : (finish G H S p w g).card ≤
    H.card + 4*hubBits V*(p.k*p.k)*(active G S).card + hubBits V*(16*g)*(2*(p.k*p.k)) := by
  apply (card_union_le ..).trans
  apply Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add_left (smallPart_size G p S) _))
  unfold bigPart
  split
  · exact grow_size _ _ p.cube
  · simp

theorem miss_base (h : Miss (finish G H S p w g) D) : Miss H D :=
  fun ⟨_,l,q⟩ => h ⟨_,l,q.mono (Subset.trans subset_union_left subset_union_left)⟩

theorem low
    (l : 8*g*hits (pick G w) (block H D p.k) < mass G w)
    (r : 8*g*hits (pick G w) (wide D) < mass G w*p.k) : LowCost p w g H D := by
  have eq : ∑ i, charge p.k H D (pick G w i) =
      (hits (pick G w) (block H D p.k):ℝ) + (hits (pick G w) (wide D):ℝ)/p.k := by
    unfold charge hits
    rw [sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,nsmul_eq_mul,
      nsmul_eq_mul,mul_one,mul_one_div]
    congr 3 <;> try apply congrArg Finset.card
    all_goals (ext; simp)
  have a : 8*(g:ℝ)*hits (pick G w) (block H D p.k) < mass G w := by exact_mod_cast l
  have b : 8*(g:ℝ)*((hits (pick G w) (wide D):ℝ)/p.k) < mass G w := by
    rw [← mul_div_assoc,div_lt_iff₀ (Nat.cast_pos.mpr p.pos)]
    exact_mod_cast r
  unfold LowCost
  rw [eq]
  push_cast
  linarith

def Retry (G : Continuous.Graph V) (S : Finset V) (p : Size V) (w : Weights V)
    (g : ℕ) (H : Edges V) :=
  ¬Spans G (finish G H S p w g) (2*G.W) S ∧
    ∃ D : Trip G, D.x ∈ S ∧ D.y ∈ S ∧ Miss (finish G H S p w g) D ∧ ¬LowCost p w g H D

theorem retry_count (hm : 0 < mass G w) (p : Size V) (S : Finset V) (g : ℕ) :
    (univ.filter fun u : Fin (samples V p.k g) → Fin (mass G w) =>
      Retry G S p w g (imageOf (pick G w) u)).card * 2 ≤ (mass G w)^samples V p.k g := by
  apply le_trans _ (count_bad hm p.pos G (pick G w) g)
  apply Nat.mul_le_mul_right
  apply card_le_card
  intro u hu
  obtain ⟨_,D,hx,hy,m,bad⟩ := (mem_filter.mp hu).2
  by_contra no
  have sm : Miss (smallPart G p S) D := fun ⟨_,l,q⟩ =>
    m ⟨_,l,q.mono (Subset.trans subset_union_right subset_union_left)⟩
  have lg : Miss (bigPart G p w g) D := fun ⟨_,l,q⟩ =>
    m ⟨_,l,q.mono subset_union_right⟩
  rw [bigPart,dite_eq_left hm] at lg
  exact bad (low (light _ no (smallPart_miss hx hy sm)) (missed_light p.pos hm lg))

end
end MLWAS.Continuous.Cube

