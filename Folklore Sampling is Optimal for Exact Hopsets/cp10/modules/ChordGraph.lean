import ChordEdges
namespace BH.Source
open Finset MeasureTheory
open Classical

def Central (R : ℝ) (p : Point) :=
  Lattice p ∧ R/3 ≤ p.1 ∧ p.1 ≤ 2*R/3 ∧ R/3 ≤ p.2 ∧ p.2 ≤ 2*R/3

noncomputable def stopped (R : ℝ) (F : Step) (L : ℕ) (a : Label) :=
  (verts F L a).filter fun v => ∀ t ≤ v.1, Box R (track F a t)

theorem stopped11 (m k n : ℕ) (hn : 3 ≤ n) (x y : ℕ → ℝ)
    (up : ∀ t < k+1, y t < y (t+1)) (a b : Label)
    (ab : a.1 < b.1) (bk : b.1 < k+2) (R : ℝ) :
    (law m (uniformFin k)).real {w | 8*(k+2:ℝ)*Real.log n / ((b.1:ℝ)-a.1) <
      (common (stopped R (chordSteps m k x y w) (m+1)) a b:ℝ)} ≤ 1/(n:ℝ)^8 := by
  apply le_trans _ (lemma11_product m k n hn x y up a b ab bk)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro w hw
  simp only [Set.mem_ofPred_eq] at hw ⊢
  refine lt_of_lt_of_le hw (Nat.cast_le.mpr (card_le_card ?_))
  intro p hp
  obtain ⟨ha,hb⟩ := mem_inter.mp hp
  exact mem_inter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp hb).1⟩

theorem step_length (x y : ℕ → ℝ) (t j : ℕ) :
    |(choice x y j t).1| ≤ chord x y t ∧ |(choice x y j t).2| ≤ chord x y t := by
  unfold choice chord
  split
  · constructor
    · exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact le_add_of_nonneg_right (sq_nonneg _))
    exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact le_add_of_nonneg_left (sq_nonneg _))
  simp [Real.sqrt_nonneg]

theorem lattice_add {p s : Point} (a : Lattice p) (b : Lattice s) : Lattice (p+s) := by
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := a
  obtain ⟨⟨l,hl⟩,⟨t,ht⟩⟩ := b
  exact ⟨⟨i+l,by simp [hi,hl]⟩,⟨j+t,by simp [hj,ht]⟩⟩

theorem choice_lattice {k : ℕ} {x y : ℕ → ℝ} {r : ℝ} (h : ConvexData k r x y)
    (j t : ℕ) (ht : t < k+1) : Lattice (choice x y j t) := by
  obtain ⟨⟨i,hi⟩,⟨l,hl⟩⟩ := h.lattice t (by omega)
  obtain ⟨⟨s,hs⟩,⟨v,hv⟩⟩ := h.lattice (t+1) (by omega)
  simp only [wv] at hi hl hs hv
  unfold choice
  split
  · exact ⟨⟨s-i,by simp [hi,hs]⟩,⟨v-l,by simp [hl,hv]⟩⟩
  exact ⟨⟨0,by simp⟩,⟨0,by simp⟩⟩

theorem route_chord {k m : ℕ} {x y : ℕ → ℝ} {r R : ℝ} (h : ConvexData k r x y)
    (w : ChSpace m k) (safe : Safe R m (fun i => chord x y (indexAt m k i w)))
    (a : Label) (st : Central R a.2) :
    Route5 R x y (fun i => indexAt m k i w) m (track (chordSteps m k x y w) a) := by
  let F := chordSteps m k x y w
  have lat (t : ℕ) : Lattice (track F a t) := by
    induction t with
    | zero => simpa [track] using st.1
    | succ i ih =>
      rw [track_next]
      exact lattice_add ih (choice_lattice h a.1 _ (index_bound i w))
  have box (t : ℕ) (ht : t ≤ m) : Box R (track F a t) := by
    obtain ⟨_,x1,x2,y1,y2⟩ := st
    have l := safe a.2.1 x1 x2 (fun i => (F a.1 i).1) (fun i _ => (step_length _ _ _ _).1) t ht
    have u := safe a.2.2 y1 y2 (fun i => (F a.1 i).2) (fun i _ => (step_length _ _ _ _).2) t ht
    refine ⟨lat t,?_⟩
    simp only [track,Prod.fst_add,Prod.snd_add,Prod.fst_sum,Prod.snd_sum]
    exact ⟨l.1,l.2.le,u.1,u.2.le⟩
  refine ⟨box,?_⟩
  intro i hi
  refine ⟨box i hi.le,box _ hi,?_⟩
  rw [track_next,add_sub_cancel_left]
  unfold chordSteps choice
  split
  · exact Or.inr rfl
  exact Or.inl rfl

theorem graph5 (m k n : ℕ) (hn : 3 ≤ n) (x y : ℕ → ℝ) (r R : ℝ)
    (h : ConvexData k r x y) (hR : 0 < R)
    (scale : (m:ℝ)*(16*r^3/(k+2:ℝ)) ≤ R/8)
    (I : Finset Label) (size : I.card ≤ n^2)
    (starts : ∀ a ∈ I, a.1 < k+2 ∧ Central R a.2) :
    ∃ w : ChSpace m k,
      (∀ a ∈ I, Unique5 R x y (fun i => indexAt m k i w) m (track (chordSteps m k x y w) a) ∧
        stopped R (chordSteps m k x y w) (m+1) a = verts (chordSteps m k x y w) (m+1) a) ∧
      Regular (chordSteps m k x y w) (m+1) n (k+2) I ∧
      Loads (chordSteps m k x y w) (m+1) n (k+2) I := by
  obtain ⟨w,safe,reg,loads⟩ := choose_chords m k n hn x y (fun t ht => (adjacent h t ht).2)
    I size (fun a ha => (starts a ha).1) R _ hR scale (average_chord h)
  refine ⟨w,?_,reg,loads⟩
  intro a ha
  have route := route_chord h w safe a (starts a ha).2
  refine ⟨unique5 h (starts a ha).1 w _ rfl route,filter_true_of_mem ?_⟩
  rintro ⟨i,v⟩ hv t ht
  have hlt := ((on_track _ _ _ _ _).mp hv).1
  exact route.1 t (le_trans ht (Nat.le_of_lt_succ hlt))

end BH.Source
