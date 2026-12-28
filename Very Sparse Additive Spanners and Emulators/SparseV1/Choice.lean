import SparseV1.Original

namespace SparseV1.Original
open SimpleGraph Finset
attribute [local instance] Classical.propDecidable
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {f g : ℕ → V} {a b i j l r : ℕ}

/-- Positive powers are unnecessary. Give each new vertex weight greater
than the weight of the entire previously ranked set. -/
theorem separate (U : Finset V) :
    ∃ w : V → ℕ, ∀ A ⊆ U, ∀ B ⊆ U, (∑ x ∈ A, w x) = ∑ x ∈ B, w x → A = B := by
  induction U using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp⟩
  | @insert u U hu ih =>
    obtain ⟨w,hw⟩ := ih
    let t := (∑ x ∈ U, w x) + 1
    let v := fun x => if x = u then t else w x
    have old (A : Finset V) (ha : A ⊆ insert u U) : A.erase u ⊆ U := by
      intro x hx
      exact (mem_insert.mp (ha (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1
    have bound (A : Finset V) (ha : A ⊆ insert u U) :
        (∑ x ∈ A.erase u, w x) < t :=
      Nat.lt_succ_of_le (sum_le_sum_of_subset (old A ha))
    have value (A : Finset V) :
        (∑ x ∈ A, v x) = (∑ x ∈ A.erase u, w x) + if u ∈ A then t else 0 := by
      have eq : (∑ x ∈ A.erase u, w x) = ∑ x ∈ A.erase u, v x := by
        apply sum_congr rfl
        intro x hx
        simp [v,(mem_erase.mp hx).1]
      rw [eq]
      by_cases h : u ∈ A
      · rw [ite_eq_left h,← sum_erase_add _ v h];simp [v]
      simp [h]
    refine ⟨v,?_⟩
    intro A ha B hb he
    rw [value,value] at he
    have ba := bound A ha
    have bb := bound B hb
    by_cases h : u ∈ A <;> by_cases k : u ∈ B <;> simp only [h,k,ite_true,ite_false] at he
    · have eq := hw _ (old A ha) _ (old B hb) (by omega)
      exact (insert_erase h).symm.trans ((congrArg (insert u) eq).trans (insert_erase k))
    · omega
    · omega
    have eq := hw _ (old A ha) _ (old B hb) (by omega)
    simpa [h,k] using eq

abbrev Path (G : SimpleGraph V) (f : ℕ → V) (a b : ℕ) := Track G ⊥ f a b

omit [DecidableEq V] in
theorem path_of_steps (hab : a ≤ b) (hd : G.edist (f a) (f b) = ↑(b-a))
    (hs : ∀ k ∈ Ico a b, G.Adj (f k) (f (k+1))) : Path G f a b := by
  have met (i j : ℕ) (hi : a ≤ i) (hij : i ≤ j) (hj : j ≤ b) :
      G.edist (f i) (f j) = ↑(j-i) := by
    apply le_antisymm (along G hij (fun k hk => hs k (Ico_subset_Ico hi hj hk)))
    have h1 := along G (hi) (f:=f) (fun k hk => hs k (Ico_subset_Ico le_rfl (hij.trans hj) hk))
    have h2 := along G hj (f:=f) (fun k hk => hs k (Ico_subset_Ico (hi.trans hij) le_rfl hk))
    have hh := (G.edist_triangle (u:=f a) (v:=f i) (w:=f b)).trans
      (add_le_add h1 ((G.edist_triangle (v:=f j)).trans (add_le_add le_rfl h2)))
    rw [hd] at hh
    by_contra! h
    obtain ⟨r,hr⟩ := ENat.ne_top_iff_exists.mp (h.trans (ENat.natCast_lt_top _)).ne
    rw [← hr] at h hh
    norm_cast at h hh
    omega
  refine ⟨met,?_⟩
  intro i j hi hij hj h
  rw [met i j hi hij.le hj] at h
  have hr := reachable_of_edist_ne_top (h.trans_lt (ENat.natCast_lt_top _)).ne
  have he : f i = f j := by simpa using hr
  have hd' := met i j hi hij.le hj
  rw [he,edist_self] at hd'
  have : 0 = j-i := by exact_mod_cast hd'
  omega

structure Best (G : SimpleGraph V) (w : V → ℕ) (f : ℕ → V) (a b : ℕ) : Prop where
  t : Path G f a b
  ordered : a ≤ b
  cost : ∀ (g : ℕ → V) l r, Path G g l r → l ≤ r → g l = f a → g r = f b →
    (∑ x ∈ seg f a b, w x) ≤ ∑ x ∈ seg g l r, w x

variable {w : V → ℕ}

theorem Best.restrict (h : Best G w f a b) (hi : a ≤ i) (hij : i ≤ j) (hj : j ≤ b) :
    Best G w f i j := by
  refine ⟨h.t.sub hi hj,hij,?_⟩
  intro g l r s hl he hf
  have eq : r-l = j-i := by
    have := s.metric l r le_rfl hl le_rfl
    rw [he,hf,h.t.metric i j hi hij hj] at this
    exact_mod_cast this.symm
  let v := fun k => if k < i ∨ j < k then f k else g (l+(k-i))
  have v1 (k : ℕ) (hk : k ≤ i ∨ j ≤ k) : v k = f k := by
    unfold v
    split
    · rfl
    next h' =>
      rcases show k = i ∨ k = j by omega with rfl|rfl
      · simpa using he
      rw [show l+(k-i) = r by omega,hf]
  have v2 (k : ℕ) (hk : i ≤ k) (hk' : k ≤ j) : v k = g (l+(k-i)) := by
    simp [v,not_lt.mpr hk,not_lt.mpr hk']
  have va := v1 a (Or.inl hi)
  have vb := v1 b (Or.inr hj)
  have hv : Path G v a b := by
    apply path_of_steps h.ordered (by rw [va,vb,h.t.metric a b le_rfl h.ordered le_rfl])
    intro k hk
    obtain ⟨ha,hb⟩ := mem_Ico.mp hk
    by_cases hm : i ≤ k ∧ k < j
    · rw [v2 k hm.1 hm.2.le,v2 (k+1) (by omega) hm.2,show l+(k+1-i)=l+(k-i)+1 by omega]
      exact s.step (by omega) (by omega)
    rw [v1 k (by omega),v1 (k+1) (by omega)]
    exact h.t.step ha hb
  let A := seg f a b \ seg f i j
  have sub : seg v a b ⊆ A ∪ seg g l r := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    by_cases hm : i ≤ k ∧ k ≤ j
    · rw [v2 k hm.1 hm.2]
      exact mem_union_right _ (mem_image_of_mem _ (mem_Icc.mpr ⟨by omega,by omega⟩))
    rw [v1 k (by omega)]
    apply mem_union_left
    refine mem_sdiff.mpr ⟨mem_image_of_mem _ hk,?_⟩
    intro hm'
    obtain ⟨u,hu,heq⟩ := mem_image.mp hm'
    exact hm ((h.t.inj (Icc_subset_Icc hi hj hu) hk heq) ▸ mem_Icc.mp hu)
  have hc := (h.cost v a b hv h.ordered va vb).trans (sum_le_sum_of_subset sub)
  have hd := sum_union_inter (s₁:=A) (s₂:=seg g l r) (f:=w)
  have hh := sum_sdiff (f:=w) (show seg f i j ⊆ seg f a b from image_mono f (Icc_subset_Icc hi hj))
  change (∑ x ∈ A, w x) + _ = _ at hh
  omega

theorem Best.reverse_cost (h : Best G w f a b) (s : Path G g l r)
    (hl : l ≤ r) (he : g r = f a) (hf : g l = f b) :
    (∑ x ∈ seg f a b, w x) ≤ ∑ x ∈ seg g l r, w x := by
  let u := fun k => g (r-k)
  have e : u 0 = f a := by simpa [u] using he
  have p : u (r-l) = f b := by unfold u;rw [show r-(r-l)=l by omega,hf]
  have t : Path G u 0 (r-l) := by
    apply path_of_steps (Nat.zero_le _)
    · rw [e,p,← he,← hf,edist_comm,s.metric l r le_rfl hl le_rfl,Nat.sub_zero]
    intro k hk
    have hx := (mem_Ico.mp hk).2
    have step := s.step (i:=r-(k+1)) (by omega) (by omega)
    rw [show r-(k+1)+1=r-k by omega] at step
    exact step.symm
  apply (h.cost u _ _ t (Nat.zero_le _) e p).trans
  apply sum_le_sum_of_subset
  intro x hx
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
  have := (mem_Icc.mp hk).2
  exact mem_image_of_mem g (mem_Icc.mpr ⟨by omega,by omega⟩)

def Ranked (w : V → ℕ) := ∀ A B : Finset V, (∑ x ∈ A, w x) = ∑ x ∈ B, w x → A = B

theorem shared (hw : Ranked w) (h : Best G w f a b) (s : Best G w g l r)
    (he : f a ∈ seg g l r) (hf : f b ∈ seg g l r) : seg f a b ⊆ seg g l r := by
  obtain ⟨i,hi,hx⟩ := mem_image.mp he
  obtain ⟨j,hj,hy⟩ := mem_image.mp hf
  obtain ⟨h1,h2⟩ := mem_Icc.mp hi
  obtain ⟨h3,h4⟩ := mem_Icc.mp hj
  rcases le_total i j with hij|hji
  · have t := s.restrict h1 hij h4
    have heq := hw _ _ (le_antisymm (h.cost g i j t.t hij hx hy)
      (t.cost f _ _ h.t h.ordered hx.symm hy.symm))
    rw [heq];exact image_mono g (Icc_subset_Icc h1 h4)
  have t := s.restrict h3 hji h2
  have heq := hw _ _ (le_antisymm (h.reverse_cost t.t hji hx hy)
    (t.reverse_cost h.t h.ordered hy.symm hx.symm))
  rw [heq];exact image_mono g (Icc_subset_Icc h3 h2)

variable [Fintype V]
noncomputable def pool (G : SimpleGraph V) (w : V → ℕ) (d : ℕ) : Family V :=
  univ.filter fun P => ∃ f a b, Best G w f a b ∧ b-a ≤ d ∧ P = seg f a b

theorem Best.available {d : ℕ} (h : Best G w f a b) : Available (pool G w d) f a b d := by
  intro i j hi hij hj hd
  exact mem_filter.mpr ⟨mem_univ _,_,_,_,h.restrict hi hij hj,hd,rfl⟩

theorem Best.intersects (h : Best G w f a b) (hw : Ranked w) (d : ℕ) :
    Interval (pool G w d) f a b := by
  intro P hp i hi j hj hx hy k hik hkj
  obtain ⟨g,l,r,s,_,rfl⟩ := (mem_filter.mp hp).2
  exact shared hw (h.restrict (mem_Icc.mp hi).1 (hik.trans hkj) (mem_Icc.mp hj).2)
    s hx hy (mem_image_of_mem _ (mem_Icc.mpr ⟨hik,hkj⟩))

theorem catalogue (G : SimpleGraph V) (hw : Ranked w) (d : ℕ) :
    Catalogue G (pool G w d) d := by
  intro P hp
  obtain ⟨f,a,b,t,hd,rfl⟩ := (mem_filter.mp hp).2
  exact ⟨⊥,f,a,b,rfl,t.t,hd,t.intersects hw d⟩

theorem ranked_exists (V : Type*) [Fintype V] [DecidableEq V] : ∃ w : V → ℕ, Ranked w := by
  obtain ⟨w,h⟩ := separate (univ : Finset V)
  exact ⟨w,fun A B => h A (subset_univ _) B (subset_univ _)⟩

theorem best_exists (w : V → ℕ) {x y : V} (hr : G.Reachable x y) :
    ∃ f : ℕ → V, f 0 = x ∧ f (G.dist x y) = y ∧ Best G w f 0 (G.dist x y) := by
  let d := G.dist x y
  let D : Family V := univ.filter fun P =>
    ∃ g l r, Path G g l r ∧ l ≤ r ∧ g l = x ∧ g r = y ∧ P = seg g l r
  obtain ⟨f,hx,hy,t⟩ := track_exists (bot_le : (⊥ : SimpleGraph V) ≤ G) hr
  have hn : D.Nonempty := ⟨_,mem_filter.mpr ⟨mem_univ _,_,_,_,t,Nat.zero_le _,hx,hy,rfl⟩⟩
  obtain ⟨P,hp,hmin⟩ := exists_min_image D (fun P => ∑ u ∈ P, w u) hn
  obtain ⟨g,l,r,s,hl,he,hf,rfl⟩ := (mem_filter.mp hp).2
  have eq := s.metric l r le_rfl hl le_rfl
  rw [he,hf,← hr.coe_dist_eq_edist] at eq
  have hd : d = r-l := ENat.natCast_inj.mp eq
  let v := fun k => g (l+k)
  have vx : v 0 = x := by simpa [v] using he
  have vy : v d = y := by unfold v;rw [show l+d = r by omega,hf]
  refine ⟨v,vx,vy,?_,Nat.zero_le _,?_⟩
  · apply path_of_steps (Nat.zero_le _)
    · rw [vx,vy,hr.coe_dist_eq_edist.symm,Nat.sub_zero]
    intro k hk
    have hk' : k < d := (mem_Ico.mp hk).2
    exact s.step (i:=l+k) (by omega) (by omega)
  intro u i j tu hij hu hv
  have sub : seg v 0 d ⊆ seg g l r := by
    intro z hz
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
    have := (mem_Icc.mp hk).2
    exact mem_image_of_mem g (mem_Icc.mpr ⟨by omega,by omega⟩)
  exact (sum_le_sum_of_subset sub).trans (hmin _ (mem_filter.mpr
    ⟨mem_univ _,_,_,_,tu,hij,hu.trans vx,hv.trans vy,rfl⟩))
end SparseV1.Original
