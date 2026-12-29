import MLWAS
namespace Projection
open MLWAS MLWAS.Continuous Finset
open scoped Classical
noncomputable section
variable {V : Type} {G : MLWAS.Continuous.Graph V}
  {x y : V} {S : Finset V} {t : ℝ}

structure Collapse (G : MLWAS.Continuous.Graph V) where
  p : V → V
  fixed : ∀ x, p (p x) = p x
  step : ∀ x, x ≠ p x → s(x,p x) ∈ G.E
  shrink : ∀ x y, s(x,y) ∈ G.E → p x ≠ p y →
    s(p x,p y) ∈ G.E ∧ G.w s(p x,p y) ≤ G.w s(x,y)

variable (P : Collapse G)

def core (P : Collapse G) := G.E.filter fun e => ∀ z ∈ e, P.p z = z
def link (P : Collapse G) (x : V) : Edges V :=
  if x = P.p x then ∅ else {s(x,P.p x)}
def layer (P : Collapse G) (S : Finset V) :=
  core P ∪ (active G S).biUnion (link P)

theorem send (r : MLWAS.Continuous.Walk G G.E x y t) :
    Within G (core P) (P.p x) (P.p y) t := by
  induction r with
  | nil => exact ⟨_,le_rfl,.nil _⟩
  | @cons x z y l e _ ih =>
    obtain ⟨_,le,u⟩ := ih
    by_cases h : P.p x = P.p z
    · rw [h]
      exact ⟨_,le.trans (le_add_of_nonneg_left (G.bounds _ e).1.le),u⟩
    obtain ⟨m,a⟩ := P.shrink x z e h
    have hc : s(P.p x,P.p z) ∈ core P := by
      refine mem_filter.mpr ⟨m,?_⟩
      intro w hw
      simp only [Sym2.mem_iff] at hw
      rcases hw with rfl|rfl <;> apply P.fixed
    exact ⟨_,add_le_add a le,.cons hc u⟩

theorem endpoint (hx : x ∈ active G S) :
    Within G (layer P S) x (P.p x) G.W := by
  by_cases h : x = P.p x
  · exact ⟨0,G.pos,by rw [← h]; exact .nil _⟩
  exact ⟨_,(G.bounds _ (P.step x h)).2,.edge (mem_union_right _
    (mem_biUnion.mpr ⟨x,hx,by simp [link,h]⟩))⟩

theorem single (S : Finset V) :
    Spans G (layer P S) (2*G.W) S ∧
    (layer P S).card ≤ (core P).card + (active G S).card := by
  refine ⟨⟨union_subset (filter_subset ..) ?_,?_⟩,?_⟩
  · intro e he
    obtain ⟨x,_,m⟩ := mem_biUnion.mp he
    unfold link at m
    split at m
    · simp at m
    next h => rw [mem_singleton.mp m]; exact P.step x h
  · intro x hx y hy t p
    by_cases h : x = y
    · subst y; exact ⟨_,.nil _,by linarith [MLWAS.Continuous.nonneg Subset.rfl p,G.pos]⟩
    obtain ⟨_,a,b⟩ := endpoint P (S:=S) (x:=x) (mem_filter.mpr ⟨hx,y,hy,Ne.symm h,_,p⟩)
    obtain ⟨_,c,d⟩ := endpoint P (S:=S) (x:=y) (mem_filter.mpr ⟨hy,x,hx,h,_,p.rev⟩)
    obtain ⟨_,f,g⟩ := send P p
    exact ⟨_,(b.append (g.mono subset_union_left)).append d.rev,by linarith⟩
  apply (card_union_le ..).trans
  apply Nat.add_le_add_left
  apply card_biUnion_le.trans
  simpa using sum_le_card_nsmul (active G S) (fun x => (link P x).card) 1
    (fun x _ => by unfold link; split <;> simp)

variable {U : ℕ → Finset V} {R : ℕ → Edges V} {L : ℕ}

theorem feasible (h : Antitone U) (L : ℕ) :
    Feasible (MLWAS.Continuous.network G U h) L (fun i => layer P (U i)) := by
  refine ⟨fun i _ => (single P _).1,?_⟩
  intro i j ij _
  apply union_subset_union_right
  intro e he
  obtain ⟨x,m,u⟩ := mem_biUnion.mp he
  obtain ⟨a,y,b,c,d⟩ := mem_filter.mp m
  exact mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨h ij a,y,h ij b,c,d⟩,u⟩

theorem bill (h : Antitone U) (ok : Feasible (MLWAS.Continuous.network G U h) L R) :
    cost L (fun i => layer P (U i)) ≤ L*(core P).card + 2*cost L R := by
  unfold cost
  rw [mul_sum,← card_range L,← smul_eq_mul,← sum_const]
  simp only [card_range]
  rw [← sum_add_distrib]
  exact sum_le_sum fun i hi => (single P _).2.trans (Nat.add_le_add_left
    (active_lower (G:=G) (S:=U i) (ok.1 i (mem_range.mp hi))) _)

variable [Fintype V]
theorem rate (h : Antitone U) (ok : Feasible (MLWAS.Continuous.network G U h) L R)
    {A : ℝ} (capacity : (L:ℝ)*(core P).card*Real.sqrt (U 0).card ≤ A*Fintype.card V*cost L R) :
    (cost L (fun i => layer P (U i)):ℝ)*Real.sqrt (U 0).card ≤
      (A+2)*Fintype.card V*cost L R := by
  have u : Real.sqrt (U 0).card ≤ Fintype.card V := by
    rw [Real.sqrt_le_iff,sq]
    exact ⟨by positivity,by exact_mod_cast (card_le_univ (U 0)).trans (Nat.le_mul_self _)⟩
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (bill P h ok))
    (Real.sqrt_nonneg _)).trans
  push_cast
  linarith only [capacity,mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α:=ℝ) (cost L R))]
end
end Projection

