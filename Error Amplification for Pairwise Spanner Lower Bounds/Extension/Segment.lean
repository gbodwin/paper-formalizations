import Amplification.Canonical
open SimpleGraph Finset Amplification
open scoped Classical
namespace Extension
noncomputable section
variable {V W : Type*} {k : ℕ} {D : Layout W V k} {H : SimpleGraph W}
  {G : SimpleGraph V} {s a b t : W}

def Tight (D : Layout W V k) (G : SimpleGraph V) (w : H.Walk a t) : Prop :=
  D.level a + w.length ≤ D.level t + D.cost G a t

lemma traceCost (step : ∀ x y, H.Adj x y → D.Step (fun _ => G) x y)
    (w : H.Walk a t) :
    D.level t + D.cost G a t ≤ D.level a + w.length ∧
    ∀ j : Fin k, D.x a j ≠ D.x t j →
      D.level a + D.level t + D.cost G a t ≤ 2*(j.val*k) + w.length := by
  obtain ⟨f,hf,h₁,_,h₂⟩ := Layout.trace step w
  have lo : D.cost G a t ≤ ∑ i, f i := by
    apply sum_le_sum
    intro i _
    obtain ⟨p,hp⟩ := hf i
    exact (dist_le p).trans_eq hp
  exact ⟨(Nat.add_le_add_left lo _).trans h₁,
    fun j ne => (Nat.add_le_add_left lo _).trans (h₂ j ne).2⟩

lemma frozen (step : ∀ x y, H.Adj x y → D.Step (fun _ => G) x y)
    {w : H.Walk a t} (h : Tight D G w) (j : Fin k) (hj : j.val*k < D.level a) :
    D.x a j = D.x t j := by
  by_contra ne
  have := (traceCost step w).2 j ne
  unfold Tight at h
  omega

lemma horizontal (step : ∀ x y, H.Adj x y → D.Step (fun _ => G) x y)
    (e : H.Adj a b) (w : H.Walk b t) (h : Tight D G (.cons e w))
    (j : Fin k) (ha : D.level a = j.val*k) (hb : D.level b = j.val*k)
    (off : ∀ i, i ≠ j → D.x a i = D.x b i) (edge : G.Adj (D.x a j) (D.x b j)) :
    Tight D G w ∧ G.dist (D.x a j) (D.x t j) = G.dist (D.x b j) (D.x t j) + 1 := by
  obtain ⟨f,hf,_⟩ := Layout.trace step w
  obtain ⟨p,_⟩ := hf j
  obtain ⟨q,hq⟩ := p.reachable.exists_walk_length_eq_dist
  have localStep := dist_le (Walk.cons edge q)
  rw [Walk.length_cons,hq] at localStep
  change G.dist (D.x a j) (D.x t j) ≤ G.dist (D.x b j) (D.x t j) + 1 at localStep
  have eq : D.cost G a t + G.dist (D.x b j) (D.x t j) =
      D.cost G b t + G.dist (D.x a j) (D.x t j) := by
    unfold Layout.cost
    rw [← sum_erase_add _ _ (mem_univ j),← sum_erase_add _ (fun i =>
      G.dist (D.x b i) (D.x t i)) (mem_univ j)]
    have same : (∑ i ∈ univ.erase j, G.dist (D.x a i) (D.x t i)) =
        ∑ i ∈ univ.erase j, G.dist (D.x b i) (D.x t i) := by
      apply sum_congr rfl
      intro i hi
      rw [off i (mem_erase.mp hi).1]
    rw [same]; omega
  have := (traceCost step w).1
  unfold Tight at *
  rw [Walk.length_cons] at h
  omega

/-- Extract a literal contiguous block of vertices, including singleton blocks.
The empty prefix condition allows adjacent horizontal steps to coalesce. -/
lemma segment (step : ∀ x y, H.Adj x y → D.Step (fun _ => G) x y)
    {F : Fin k → V → W} (hf : D.CopyAt s t F) (i : Fin k)
    (ht : i.val*k ≤ D.level t) (w : H.Walk a t) (h : Tight D G w)
    (ha : D.level a ≤ i.val*k) (late : ∀ j, i < j → D.x a j = D.x s j) :
    ∃ p : G.Walk (D.x a i) (D.x t i), p.length = G.dist (D.x a i) (D.x t i) ∧
      ∃ l r, w.support = l ++ p.support.map (F i) ++ r ∧ (D.level a = i.val*k → l = []) := by
  induction w with
  | @nil x =>
    have fx := hf i x ⟨by omega,fun _ _ => rfl,late⟩
    exact ⟨.nil,by simp,[],[],by simp [fx],fun _ => rfl⟩
  | @cons a b t e w ih =>
    have atLayer (eq : D.level a = i.val*k) : F i (D.x a i) = a := by
      apply hf i a
      refine ⟨eq,?_,late⟩
      intro j hj
      apply frozen step h j
      rw [eq]
      exact Nat.mul_lt_mul_of_pos_right hj (Nat.zero_lt_of_lt i.isLt)
    have before (lt : D.level a < i.val*k) (le : D.level b ≤ i.val*k)
        (same : ∀ j, i ≤ j → D.x a j = D.x b j) (hw : Tight D G w) :
        ∃ p : G.Walk (D.x a i) (D.x t i), p.length = G.dist (D.x a i) (D.x t i) ∧
          ∃ l r, (Walk.cons e w).support = l ++ p.support.map (F i) ++ r ∧
            (D.level a = i.val*k → l = []) := by
      obtain ⟨p,hp,l,r,he,_⟩ := ih hf ht hw le
        (fun j hj => (same j hj.le).symm.trans (late j hj))
      rw [same i le_rfl]
      exact ⟨p,hp,a::l,r,by rw [Walk.support_cons,he]; rfl,fun e => (lt.ne e).elim⟩
    rcases step a b e with ⟨same,up,_⟩|⟨j,aj,bj,off,edge⟩
    · have eq : D.cost G a t = D.cost G b t := by simp only [Layout.cost,same]
      have l := (traceCost step w).1
      unfold Tight at h
      rw [Walk.length_cons] at h
      have hw : Tight D G w := by unfold Tight; omega
      rcases ha.eq_or_lt with ai|ai
      · have done : D.x a i = D.x t i := (congrFun same i).trans (frozen step hw i (by omega))
        have fx := atLayer ai
        rw [done] at fx ⊢
        exact ⟨.nil,by simp,[],w.support,by simp [fx],fun _ => rfl⟩
      · exact before ai (by omega) (fun j _ => congrFun same j) hw
    · obtain ⟨hw,hj⟩ := horizontal step e w h j aj bj off edge
      have ji : j ≤ i := Nat.le_of_mul_le_mul_right (aj ▸ ha) (Nat.zero_lt_of_lt i.isLt)
      rcases ji.eq_or_lt with rfl|lt
      · obtain ⟨p,hp,l,r,he,hl⟩ := ih hf ht hw bj.le
          (fun j hj => (off j hj.ne').symm.trans (late j hj))
        rw [hl bj,List.nil_append] at he
        refine ⟨.cons edge p,by rw [Walk.length_cons,hp,hj],[],r,?_,fun _ => rfl⟩
        simp only [Walk.support_cons,List.map_cons,List.nil_append,List.cons_append,
          atLayer aj,he]
      · exact before (by rw [aj]; exact Nat.mul_lt_mul_of_pos_right lt (Nat.zero_lt_of_lt i.isLt))
          (bj.le.trans (aj ▸ ha)) (fun j hj => off j (lt.trans_le hj).ne') hw

open Product in
theorem literal_layer {T : Finset V} (hk : 0 < k) {u v : Fin k → T}
    (w : (graph G T k).Walk (first hk u) (last hk v))
    (hw : w.length = (graph G T k).dist (first hk u) (last hk v)) (i : Fin k) :
    ∃ p : G.Walk (vec u i) (vec v i), p.length = G.dist (vec u i) (vec v i) ∧
      p.support.map (lift u v i) <:+: w.support := by
  have st : ∀ a b, (graph G T k).Adj a b → (lay T k).Step (fun _ => G) a b :=
    fun _ _ e => step e
  obtain ⟨_,hf,_⟩ := Layout.trace st w
  have reach (j : Fin k) : G.Reachable (vec u j) (vec v j) := by
    obtain ⟨p,_⟩ := hf j
    exact p.reachable
  have h : Tight (lay T k) G w := by
    unfold Tight
    rw [hw,exact_distance hk u v reach]
    exact Nat.zero_add _ |>.le
  have ht : i.val*k ≤ (k-1)*k := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨p,hp,l,r,e,_⟩ := segment st (copies hk u v) i ht w h (Nat.zero_le _) (fun _ _ => rfl)
  exact ⟨p,hp,l,r,e.symm⟩
end
end Extension
