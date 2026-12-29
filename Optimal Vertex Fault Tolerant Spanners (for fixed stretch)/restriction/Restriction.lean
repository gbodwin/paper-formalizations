import FixedStretch.Hereditary
import FixedStretch.Blowup

/-! Greedy reruns in Appendix A, using the original relative order of tied edges.
The ambient and restricted vertex types can differ. -/
namespace FixedStretch.Restriction
open SimpleGraph VFTSpanners Finset
attribute [local instance] Classical.propDecidable
variable {V W : Type} [DecidableEq V] [DecidableEq W]

noncomputable def chosen (m : Mode) (w : Sym2 V → ℝ) (s f : ℕ) (l : List (Sym2 V)) :=
  match m with
  | .vertex => greedyEdges w s f l
  | .edge => run w s f l

def stop (m : Mode) (w : Sym2 V → ℝ) (s f : ℕ) (T : Finset (Sym2 V)) (e : Sym2 V) : Prop :=
  match m with
  | .vertex => Covered (edgeGraph T) w s f e
  | .edge => Protected (edgeGraph T) w s f e

theorem step (m : Mode) (w : Sym2 V → ℝ) (s f : ℕ) (e : Sym2 V) (l : List (Sym2 V)) :
    chosen m w s f (e::l) =
      if stop m w s f (chosen m w s f l) e then chosen m w s f l
      else insert e (chosen m w s f l) := by
  cases m <;> simp [chosen,stop,run,greedyEdges] <;> congr 1

theorem chosen_sub (m : Mode) (w : Sym2 V → ℝ) (s f : ℕ) (l : List (Sym2 V)) :
    chosen m w s f l ⊆ l.toFinset := by
  cases m
  · exact greedyEdges_subset w s f l
  · exact run_subset w s f l

/-- Lines 758–760. Discard any collection of rejected edges. -/
theorem discard (m : Mode) (w : Sym2 V → ℝ) (s f : ℕ) (l : List (Sym2 V))
    (keep : Sym2 V → Bool) (h : ∀ e ∈ chosen m w s f l, keep e = true) :
    chosen m w s f (l.filter keep) = chosen m w s f l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [step] at h ⊢
    split at h
    · rename_i ht
      by_cases he : keep e = true
      · rw [List.filter_cons_of_pos he,step,ih h,ite_eq_left ht]
      · rw [List.filter_cons_of_neg he,ih h,ite_eq_left ht]
    · rename_i ht
      have he := h e (mem_insert_self _ _)
      rw [List.filter_cons_of_pos he,step,ih (fun x hx => h x (mem_insert_of_mem hx)),
        ite_eq_right ht]

private theorem lift_cover (i : W ↪ V) (w : Sym2 V → ℝ) (s f : ℕ)
    {A : SimpleGraph W} {B : SimpleGraph V} (sub : ∀ ⦃x y⦄, A.Adj x y → B.Adj (i x) (i y))
    (e : Sym2 W) (h : Covered A (w ∘ i.sym2Map) s f e) :
    Covered B w s f (i.sym2Map e) := by
  let g : A →g B := ⟨i,fun h => sub h⟩
  have wt {x y : W} (p : A.Walk x y) :
      walkWeight w (p.map g) = walkWeight (w ∘ i.sym2Map) p := by
    induction p with
    | nil => rfl
    | cons _ _ ih => rw [Walk.map_cons,walkWeight_cons,walkWeight_cons,ih]; rfl
  intro u v he F hF hu hv
  obtain ⟨x,y,hh,rfl,rfl⟩ : ∃ x y, s(x,y) = e ∧ i x = u ∧ i y = v := by
    induction e using Sym2.ind with
    | _ a b =>
      change s(u,v) = s(i a,i b) at he
      rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨a,b,rfl,rfl,rfl⟩
      · exact ⟨b,a,Sym2.eq_swap,rfl,rfl⟩
  let T := F.preimage i i.injective.injOn
  have ht : T.card ≤ f := by
    rw [← card_map (f := i)]
    exact le_trans (card_le_card (show T.map i ⊆ F by
      intro a ha
      obtain ⟨z,hz,rfl⟩ := mem_map.mp ha
      exact mem_preimage.mp hz)) hF
  obtain ⟨p,hp,hw⟩ := h x y hh T ht (fun hx => hu (mem_preimage.mp hx))
    (fun hy => hv (mem_preimage.mp hy))
  refine ⟨p.map g,?_,(wt p).trans_le hw⟩
  intro z hz
  rw [Walk.support_map] at hz
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
  exact fun hz => hp a ha (mem_preimage.mpr hz)

theorem lift_stop (m : Mode) (i : W ↪ V) (w : Sym2 V → ℝ) (s f : ℕ)
    {T : Finset (Sym2 W)} {E : Finset (Sym2 V)} (hT : T.map i.sym2Map ⊆ E)
    (x : Sym2 W) (hx : stop m (w ∘ i.sym2Map) s f T x) :
    stop m w s f E (i.sym2Map x) := by
  have sub : ∀ ⦃a b⦄, (edgeGraph T).Adj a b → (edgeGraph E).Adj (i a) (i b) := by
    intro a b h
    have h' := (mem_edgeGraph _ _).mp ((mem_edgeSet _).mpr h)
    exact (mem_edgeSet _).mp ((mem_edgeGraph _ _).mpr
      ⟨hT (mem_map.mpr ⟨_,h'.1,rfl⟩),i.injective.ne h.ne⟩)
  cases m
  · exact lift_cover i w s f sub x hx
  · intro F hF hxF
    let D := F.preimage i.sym2Map i.sym2Map.injective.injOn
    have hd : D.card ≤ f := by
      rw [← card_map (f := i.sym2Map)]
      exact le_trans (card_le_card (show D.map i.sym2Map ⊆ F by
        intro e he
        obtain ⟨d,hd,rfl⟩ := mem_map.mp he
        exact mem_preimage.mp hd)) hF
    refine lift_cover i w s 0 ?_ x (hx D hd (fun h => hxF (mem_preimage.mp h)))
    intro a b hab
    obtain ⟨ha,hb⟩ := deleteEdges_adj.mp hab
    exact deleteEdges_adj.mpr ⟨sub ha,fun h => hb (mem_preimage.mpr h)⟩

/-- A selected subgraph, even on a smaller vertex type, is itself a greedy
fixed point when run in the inherited order. -/
theorem rerun (m : Mode) (i : W ↪ V) (w : Sym2 V → ℝ) (s f : ℕ)
    (l : List (Sym2 V)) (hn : l.Nodup)
    (T : Finset (Sym2 W)) (ht : T.map i.sym2Map ⊆ chosen m w s f l) :
    ∃ r : List (Sym2 W), (r.map i.sym2Map).Sublist l ∧ r.toFinset = T ∧
      chosen m (w ∘ i.sym2Map) s f r = T := by
  induction l generalizing T with
  | nil =>
    have h : T = ∅ := by
      have h' := ht.trans (chosen_sub m w s f [])
      simpa using h'
    subst T
    refine ⟨[],List.Sublist.slnil,rfl,?_⟩
    cases m <;> simp [chosen,greedyEdges,run]
  | cons e l ih =>
    obtain ⟨he,hnTail⟩ := List.nodup_cons.mp hn
    rw [step] at ht
    have hsub : T.map i.sym2Map ⊆ insert e (chosen m w s f l) := by
      split at ht
      · exact ht.trans (subset_insert _ _)
      · exact ht
    by_cases hx : e ∈ T.map i.sym2Map
    · obtain ⟨x,hxT,rfl⟩ := mem_map.mp hx
      have tail : (T.erase x).map i.sym2Map ⊆ chosen m w s f l := by
        rw [map_erase]
        intro z hz
        exact (mem_insert.mp (hsub (mem_of_mem_erase hz))).resolve_left (ne_of_mem_erase hz)
      have fail : ¬stop m w s f (chosen m w s f l) (i.sym2Map x) := by
        intro h
        rw [ite_eq_left h] at ht
        exact he (List.mem_toFinset.mp (chosen_sub _ _ _ _ _ (ht hx)))
      obtain ⟨r,hs,hr,ho⟩ := ih hnTail _ tail
      refine ⟨x::r, List.Sublist.cons_cons _ hs,?_,?_⟩
      · rw [List.toFinset_cons,hr,insert_erase hxT]
      rw [step,ho,ite_eq_right (mt (lift_stop m i w s f tail x) fail),insert_erase hxT]
    · have tail : T.map i.sym2Map ⊆ chosen m w s f l := by
        intro z hz
        exact (mem_insert.mp (hsub hz)).resolve_left (fun h => hx (h ▸ hz))
      obtain ⟨r,hs,hr,ho⟩ := ih hnTail _ tail
      exact ⟨r,List.Sublist.cons _ hs,hr,ho⟩

variable [Fintype V]

noncomputable def result (m : Mode) (G : SimpleGraph V) (w : Sym2 V → ℝ) (s f : ℕ) :=
  match m with
  | .vertex => greedyOutput G w s f
  | .edge => output G w s f

theorem induced_rerun (m : Mode) (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (s f : ℕ) (S : Finset V) :
    let J := (result m G w s f).induce (↑S : Set V)
    let i := Function.Embedding.subtype (fun x => x ∈ (↑S : Set V))
    ∃ r : List (Sym2 (↑S : Set V)), (r.map i.sym2Map).Sublist (greedyInput G w) ∧
      r.Nodup ∧ r.toFinset = J.edgeFinset ∧
      r.Pairwise (fun e d => w (i.sym2Map d) ≤ w (i.sym2Map e)) ∧
      chosen m (w ∘ i.sym2Map) s f r = J.edgeFinset := by
  intro J i
  have hn := (greedyInput_perm G w).nodup_iff.mpr G.edgeFinset.nodup_toList
  have he : (result m G w s f).edgeFinset = chosen m w s f (greedyInput G w) := by
    cases m
    · exact greedyOutput_edgeFinset G w s f
    · exact output_edgeFinset G w s f
  have hs : J.edgeFinset.map i.sym2Map ⊆ chosen m w s f (greedyInput G w) := by
    rw [← he]
    intro d hd
    obtain ⟨e,he',rfl⟩ := mem_map.mp hd
    let j : J →g result m G w s f := ⟨i,fun h => h⟩
    exact mem_edgeFinset.mpr (j.map_mem_edgeSet (mem_edgeFinset.mp he'))
  obtain ⟨r,hr,ht,ho⟩ := rerun m i w s f _ hn _ hs
  exact ⟨r,hr,List.Nodup.of_map _ (hn.sublist hr),ht,
    List.pairwise_map.mp ((greedyInput_sorted G w).sublist hr),ho⟩

/-- Finite premise for the reduction at the end of Appendix A. The regular
input itself must survive Algorithm 1 in a valid order, including the
possibility of ties. A threshold M is allowed, independently of f. -/
def RegularCase (m : Mode) (k M C : ℕ) : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (J : SimpleGraph X)
    (w : Sym2 X → ℝ) (f D : ℕ) (r : List (Sym2 X)),
    M ≤ Fintype.card X → 1 ≤ f → (∀ e, 0 ≤ w e) →
    (∀ x, D ≤ J.degree x ∧ J.degree x ≤ Reg.ratio (2*k)*D) →
    r.Nodup → r.toFinset = J.edgeFinset → r.Pairwise (fun e d => w d ≤ w e) →
    chosen m w (2*k-1) f r = J.edgeFinset →
    J.edgeFinset.card^k ≤ C*(Fintype.card X)^(k+1)*f^(k-1)

/-- Lemma 5, hence Lemma 1 at k=2. The proof uses the regularization
estimate and the greedy rerun. No general spanner size bound is invoked. -/
theorem reduction (m : Mode) (k M C : ℕ) (hk : 1 ≤ k) (reg : RegularCase m k M C)
    (G : SimpleGraph V) (w : Sym2 V → ℝ) (f : ℕ)
    (hn : M^(2*k)+1 ≤ Fintype.card V) (hf : 1 ≤ f) (hw : ∀ e, 0 ≤ w e) :
    (result m G w (2*k-1) f).edgeFinset.card^k ≤
      4^k*(C+1)*(Fintype.card V)^(k+1)*f^(k-1) := by
  let H := result m G w (2*k-1) f
  by_cases hd : 4^k*(Fintype.card V)^(k+1) ≤ H.edgeFinset.card^k
  case neg =>
    apply (lt_of_not_ge hd).le.trans
    exact (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  obtain ⟨S,hs,⟨D,hD⟩,horder,hm⟩ := Reg.lemma5 H k hk (by omega) hd
  have hM : M ≤ S.card := by
    by_contra! hlt
    have hle := Nat.pow_le_pow_left hlt.le (2*k)
    omega
  obtain ⟨r,_,hnd,hr,hsort,hout⟩ := induced_rerun m G w (2*k-1) f S
  let i := Function.Embedding.subtype (fun x => x ∈ (↑S : Set V))
  have hreg : Reg.edges H S ^ k ≤ C*S.card^(k+1)*f^(k-1) := by
    have hx := reg (↑S : Set V) (H.induce (↑S : Set V)) (w ∘ i.sym2Map) f D r
      (by simpa using hM) hf (fun e => hw _) hD hnd hr hsort hout
    rw [show Fintype.card (↑S : Set V) = S.card by simp] at hx
    exact hx
  apply Nat.le_of_mul_le_mul_right _ (show 0 < S.card^(k+1) from pow_pos (card_pos.mpr hs) _)
  apply hm.trans
  rw [mul_pow]
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hreg)).trans
  exact (le_of_eq (by ring : 4^k*(C*S.card^(k+1)*f^(k-1))*
    (Fintype.card V)^(k+1) = 4^k*C*(Fintype.card V)^(k+1)*f^(k-1)*S.card^(k+1))).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.le_succ _)))))

end FixedStretch.Restriction
