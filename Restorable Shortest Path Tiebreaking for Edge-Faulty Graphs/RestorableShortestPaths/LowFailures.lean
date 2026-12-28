import RestorableShortestPaths.BaselineFailures

/-!
# Nonstandard replacements for two faults

Independent reviewer proof adopted from SHA-256
5e0e9a7336f224d8de19bd1e791588fcbac1219fb3d363ff95a3b863d76c9333.

Variant of Gupta–Khan §5.3.1.  For each t, include the baseline routes
from S into t, plus every one-fault replacement whose failure occurs
in the final L arcs of its baseline or whose last L tails already lie
on the baseline.  We count all final arcs resulting from arbitrary
failures internal to this enlarged vertex set.
-/
namespace RestorableShortestPaths.InternalFaults

universe u v
variable {V : Type u} {W : Type v} {G H : Graph V} {s t x y : V}
  {p q F : Route V} {B : V → Prop} {π : Scheme V} {ρ : Family V} {e : Arc V}
  {S : Finset V} {L : Nat}

theorem endpoints (hπ : Tiebreaking G π) (he : e ∈ π s t) :
    e.1 ∈ vertices t (π s t) ∧ e.2 ∈ vertices t (π s t) := by
  have hr : Reach G s t := by
    by_contra h
    simp [hπ.miss h] at he
  refine ⟨List.mem_append_left _ (List.mem_map.mpr ⟨e,he,rfl⟩),?_⟩
  obtain ⟨a,b,hp,_,_,hb⟩ := (hπ.hit hr).walk.cutArc he
  rw [hp]
  simp only [vertices,List.map_append,List.map_cons,List.append_assoc,List.cons_append]
  exact List.mem_append_right _ (List.mem_cons_of_mem _ hb.start_mem)

theorem inside_one (hπ : Tiebreaking G π) (hs : s ∈ S) (he : e ∈ π s t) :
    inside (baseline π S t) [e] := by
  intro f hf
  obtain rfl := List.mem_singleton.mp hf
  exact ⟨⟨s,hs,(endpoints hπ he).1⟩,⟨s,hs,(endpoints hπ he).2⟩⟩

def lastArcs (L : Nat) (p : Route V) := p.drop (p.length-L)

theorem lastArcs_length (L : Nat) (p : Route V) : (lastArcs L p).length ≤ L := by
  simp only [lastArcs,List.length_drop]
  omega

/-- Failure in the last L arcs, or a replacement whose final L tails
are on the union of the baseline paths. -/
def cheap (ρ : Family V) (S : Finset V) (t : V) (L : Nat) (s : V) (e : Arc V) : Prop :=
  e ∈ lastArcs L (ρ [] s t) ∨
    ∀ x ∈ (lastArcs L (ρ [e] s t)).map Prod.fst, baseline (ρ []) S t x

def expanded (ρ : Family V) (S : Finset V) (t : V) (L : Nat) (x : V) : Prop :=
  baseline (ρ []) S t x ∨
    ∃ s ∈ S, ∃ e ∈ ρ [] s t, cheap ρ S t L s e ∧ x ∈ vertices t (ρ [e] s t)

variable [DecidableEq V]

def extras (ρ : Family V) (S : Finset V) (t : V) (L : Nat) : Finset V :=
  S.biUnion fun s => (lastArcs L (ρ [] s t)).toFinset.biUnion fun e =>
    ((lastArcs L (ρ [e] s t)).map Prod.fst).toFinset

theorem extras_card : (extras ρ S t L).card ≤ S.card * L^2 := by
  unfold extras
  apply Finset.card_biUnion_le.trans
  rw [← Finset.sum_const_nat (s := S) (m := L^2) (f := fun _ => L^2) (fun _ _ => rfl)]
  apply Finset.sum_le_sum
  intro s _
  let D := (lastArcs L (ρ [] s t)).toFinset
  have hd : D.card ≤ L := (List.toFinset_card_le _).trans (lastArcs_length _ _)
  rw [Nat.pow_two]
  apply Finset.card_biUnion_le.trans
  apply le_trans _ (Nat.mul_le_mul_right L hd)
  rw [← Finset.sum_const_nat (s := D) (m := L) (f := fun _ => L) (fun _ _ => rfl)]
  apply Finset.sum_le_sum
  intro e _
  apply (List.toFinset_card_le _).trans
  rw [List.length_map]
  exact lastArcs_length _ _

theorem extra_mem (hπ : Tiebreaking G (ρ []))
    (hr : ∀ a ∈ S, ∀ b ∈ ρ [] a t, Tiebreaking (G.without [b]) (ρ [b]))
    (hx : expanded ρ S t L x) (hb : ¬baseline (ρ []) S t x)
    (hw : Walk (trimmed G (baseline (ρ []) S t)) x t p) (hl : p.length ≤ L) :
    x ∈ extras ρ S t L := by
  obtain ⟨s,hs,e,he,hc,hm⟩ := hx.resolve_left hb
  have hne : x ≠ t := by
    rintro rfl
    exact hb ⟨s,hs,List.mem_append_right _ List.mem_cons_self⟩
  have hsingle : baseline (ρ [e]) {s} t x := ⟨s,Finset.mem_singleton_self _,hm⟩
  have hw' := hw.mono (sub (inside_one hπ hs he))
  have hlast := near_mem (hr s hs e he) hsingle hne hw' hl
  have hh : x ∈ (lastArcs L (ρ [e] s t)).map Prod.fst := by
    simpa [near,lastArcs] using hlast
  rcases hc with hc | hc
  · exact Finset.mem_biUnion.mpr ⟨s,hs,Finset.mem_biUnion.mpr
      ⟨e,List.mem_toFinset.mpr hc,List.mem_toFinset.mpr hh⟩⟩
  · exact (hb (hc x hh)).elim

variable [Fintype V] [Lean.Grind.AddCommMonoid W] [LE W] [Std.IsPreorder W]
  [Lean.Grind.OrderedAdd W] {w : Arc V → W}

/-- A final arc that is internal at its tail, or obtained from an
independent optimal path in the trimmed graph. -/
def Exit (G : Graph V) (B : V → Prop) (w : Arc V → W) (t x : V) : Prop :=
  (B x ∧ G.adj x t) ∨ ∃ a q, B a ∧ Opt (trimmed G B) w a t q ∧ Ends q x t

/-- Any short exit from the enlarged set, outside the baseline itself,
is charged to U.  This applies to a common set U for the entire class. -/
theorem enlarged_charge (hπ : Tiebreaking G π) (hL : 0 < L)
    (hb : ∀ a, baseline π S t a → B a) (U : Finset V)
    (hu : ∀ a q, B a → ¬ baseline π S t a →
      Walk (trimmed G (baseline π S t)) a t q → q.length ≤ L → a ∈ U)
    (hx : Exit G B w t x) :
    x ∈ (near π S t L ∪ U) ∨
    (fiber (trimmed G B) w t x ∩ (near π S t L ∪ U)).Nonempty ∨
    L ≤ (fiber (trimmed G B) w t x).card := by
  rcases hx with ⟨hxB,hadj⟩ | ⟨a,q,ha,hq,hend⟩
  · have hne : x ≠ t := fun h => G.loopless (h ▸ hadj)
    refine Or.inl (Finset.mem_union.mpr ?_)
    by_cases hxb : baseline π S t x
    · exact Or.inl (near_mem hπ hxb hne (.single hadj) hL)
    · exact Or.inr (hu x _ hxB hxb (.single ⟨hadj,fun h => hxb h.1⟩) hL)
  by_cases hqL : L ≤ q.length
  · exact Or.inr (Or.inr (hqL.trans (length_le_fiber hq hend)))
  have hne : a ≠ t := by
    rintro rfl
    have hm := hend.mem
    simp [hq.shortest.eq_nil] at hm
  refine Or.inr (Or.inl ⟨a,Finset.mem_inter.mpr ⟨mem_fiber.mpr ⟨q,hq,hend⟩,Finset.mem_union.mpr ?_⟩⟩)
  by_cases hab : baseline π S t a
  · exact Or.inl (near_mem hπ hab hne (hq.shortest.walk.mono (fun h => h.1)) (by omega))
  · have hsub : Subgraph (trimmed G B) (trimmed G (baseline π S t)) := by
      intro u v hadj
      exact ⟨hadj.1,fun h => hadj.2 ⟨hb _ h.1,hb _ h.2⟩⟩
    exact Or.inr (hu a _ ha hab (hq.shortest.walk.mono hsub) (by omega))

theorem enlarged_bound (hπ : Tiebreaking G π) (hL : 0 < L)
    (hb : ∀ a, baseline π S t a → B a) (U : Finset V)
    (hu : ∀ a q, B a → ¬ baseline π S t a →
      Walk (trimmed G (baseline π S t)) a t q → q.length ≤ L → a ∈ U)
    (A : Finset V) (ha : ∀ x ∈ A, Exit G B w t x) :
    L * A.card ≤ 2*(S.card * L + U.card)*L + Fintype.card V := by
  have hh := charge_bound A (near π S t L ∪ U) (fiber (trimmed G B) w t)
    (fun _ _ hne => disjoint_fibers hne)
    (fun x hx => enlarged_charge hπ hL hb U hu (ha x hx))
  apply hh.trans
  apply Nat.add_le_add_right
  have hu' : (near π S t L ∪ U).card ≤ S.card*L + U.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_right near_card _)
  rw [two_mul,Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hu') (Nat.mul_le_mul_right _ hu')

/-- No preference, stability or consistency requirement on the one-fault
paths. Their individual shortestness in the stated graph is enough. -/
theorem pa_bound (hπ : Tiebreaking G (ρ []))
    (hr : ∀ a ∈ S, ∀ b ∈ ρ [] a t, Tiebreaking (G.without [b]) (ρ [b])) (hL : 0 < L)
    (A : Finset V) (ha : ∀ x ∈ A, Exit G (expanded ρ S t L) w t x) :
    L * A.card ≤ 4*(Fintype.card V + S.card * L^3) := by
  have hh := enlarged_bound hπ hL (fun _ hx => Or.inl hx) (extras ρ S t L)
    (fun _ _ hx hb hw hl => extra_mem hπ hr hx hb hw hl) A ha
  have hle : S.card * L ≤ S.card * L^2 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)
  have hsmall : 2*(S.card * L + (extras ρ S t L).card)*L ≤ 4*(S.card * L^3) := by
    apply (Nat.mul_le_mul_right L (Nat.mul_le_mul_left 2 (Nat.add_le_add hle extras_card))).trans
    rw [← two_mul,← Nat.mul_assoc,show 2*2=4 by decide,show L^3=L^2*L from Nat.pow_succ _ _]
    exact le_of_eq (by simp only [Nat.mul_assoc])
  omega

omit [DecidableEq V] [Fintype V] in
private theorem walk_ends (hw : Walk G s t p) (hne : p ≠ []) : ∃ x, Ends p x t := by
  induction hw with
  | nil => exact (hne rfl).elim
  | @cons a b t p hadj hw ih =>
    by_cases h : p = []
    · subst p
      obtain rfl := hw.nil_eq
      exact ⟨a,[],rfl⟩
    · obtain ⟨x,q,hq⟩ := ih h
      exact ⟨x,_::q,by rw [hq];rfl⟩

omit [DecidableEq V] [Fintype V] in
private theorem replace_tail {a : V} {r : Route V} (hp : Shortest G s t (p ++ q))
    (h₁ : Walk G s a p) (h₂ : Walk G a t q) (hr : Shortest G a t r) :
    Shortest G s t (p ++ r) := by
  refine ⟨h₁.append hr.walk,fun z hz => ?_⟩
  have h := hp.min _ hz
  simp only [List.length_append] at h ⊢
  exact (Nat.add_le_add_left (hr.min _ h₂) _).trans h

omit [DecidableEq V] [Fintype V] [Std.IsPreorder W] [Lean.Grind.OrderedAdd W] in
theorem exit_cover (hg : Generated (trimmed G B) w π) (hs : B s) (hi : inside B F)
    (hp : Shortest (G.without F) s t p) (hne : s ≠ t) :
    ∃ q x, Shortest (G.without F) s t q ∧ Ends q x t ∧ Exit G B w t x := by
  induction hn : p.length using Nat.strong_induction_on generalizing s p with
  | h n ih =>
  by_cases h : ∀ e ∈ p, ¬(B e.1 ∧ B e.2)
  · have ht : Walk (trimmed G B) s t p :=
      hp.walk.transfer fun e hm => ⟨G.without_sub F (hp.walk.mem_adj hm),h e hm⟩
    have ho := hg.hit ht.reach
    have hw := ho.shortest.walk.mono (sub hi)
    obtain ⟨x,he⟩ := walk_ends hw (fun he => hne (Walk.nil_eq (he ▸ hw : Walk (G.without F) s t [])))
    exact ⟨_,x,⟨hw,fun z hz => (ho.shortest.min _ ht).trans (hp.min _ hz)⟩,he,
      Or.inr ⟨s,_,hs,ho,he⟩⟩
  push Not at h
  obtain ⟨⟨a,b⟩,hm,ha,hb⟩ := h
  obtain ⟨l,r,rfl,hl,hadj,hr⟩ := hp.walk.cutArc hm
  rw [show l ++ (a,b) :: r = (l ++ [(a,b)]) ++ r by simp] at hp
  have hleft := hl.append (.single hadj)
  have hright := hp.right hleft hr
  by_cases hbt : b = t
  · subst b
    obtain rfl := hright.eq_nil
    exact ⟨_,a,hp,⟨l,by simp⟩,Or.inl ⟨ha,G.without_sub F hadj⟩⟩
  have hlt : r.length < n := by simp at hn;omega
  obtain ⟨q,x,hq,⟨d,hd⟩,he⟩ := ih _ hlt hb hright hbt rfl
  refine ⟨_,x,replace_tail hp hleft hr hq,⟨(l++[(a,b)])++d,?_⟩,he⟩
  simp only [hd,List.append_assoc]

/-- A target-local certificate usable by a last-edge preserver argument. -/
def Serves (G : Graph V) (A : Finset V) (s t : V) (F : Route V) : Prop :=
  Reach (G.without F) s t → s ≠ t →
    ∃ q x, Shortest (G.without F) s t q ∧ Ends q x t ∧ x ∈ A

/-- The set of predecessors depends on the target and the enlarged set.
Only the final legs use the independent choice of weights. -/
theorem pa_cover (hπ : Tiebreaking G (ρ []))
    (hr : ∀ a ∈ S, ∀ b ∈ ρ [] a t, Tiebreaking (G.without [b]) (ρ [b])) (hL : 0 < L) :
    ∃ A : Finset V, L * A.card ≤ 4*(Fintype.card V + S.card * L^3) ∧
      (∀ x ∈ A, G.adj x t) ∧
      ∀ s ∈ S, ∀ F, inside (expanded ρ S t L) F → Serves G A s t F := by
  classical
  let B := expanded ρ S t L
  obtain ⟨b,δ,_,_,h⟩ := theorem20 (trimmed G B) finiteVertices
  obtain ⟨τ,hτ⟩ := (h 0).generate
  have hg : Generated (trimmed G B) (perturbed b δ) (τ []) :=
    hτ [] (by simp [Valid]) le_rfl
  let A := Finset.univ.filter (fun x => Exit G B (perturbed b δ) t x)
  refine ⟨A,pa_bound (w := perturbed b δ) hπ hr hL A (fun _ hx => (Finset.mem_filter.mp hx).2),?_,?_⟩
  · intro x hx
    rcases (Finset.mem_filter.mp hx).2 with ⟨_,hadj⟩ | ⟨_,_,_,ho,he⟩
    · exact hadj
    · exact (ho.shortest.walk.mem_adj he.mem).1
  · intro s hs F hi hj hne
    have hb : B s := Or.inl ⟨s,hs,(hπ.hit (hj.mono (G.without_sub F))).walk.start_mem⟩
    obtain ⟨p,hp⟩ := hj.shortest
    obtain ⟨q,x,hq,he,hx⟩ := exit_cover hg hb hi hp hne
    exact ⟨q,x,hq,he,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩

omit [Fintype V] [DecidableEq V] in
theorem cheap_of_merge {a b r : Route V}
    (hrepl : ρ [e] s t = a ++ r) (hbase : ρ [] y t = b ++ r)
    (hy : y ∈ S) (hle : L ≤ r.length) : cheap ρ S t L s e := by
  right
  intro x hx
  simp only [lastArcs,hrepl,List.length_append] at hx
  rw [show a.length + r.length - L = a.length + (r.length - L) by omega,
    ← List.drop_drop,List.drop_left] at hx
  refine ⟨y,hy,?_⟩
  rw [hbase]
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hx
  exact List.mem_append_left _ (List.mem_map.mpr
    ⟨d,List.mem_append_right _ (List.mem_of_mem_drop hd),rfl⟩)

omit [Fintype V] [DecidableEq V] in
theorem inside_two (hπ : Tiebreaking G (ρ [])) (hs : s ∈ S) (he : e ∈ ρ [] s t)
    (hr : Tiebreaking (G.without [e]) (ρ [e])) (hc : cheap ρ S t L s e)
    {f : Arc V} (hf : f ∈ ρ [e] s t) : inside (expanded ρ S t L) [e,f] := by
  have h₁ := inside_one hπ hs he _ List.mem_cons_self
  have h₂ := endpoints hr hf
  intro d hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl
  · exact ⟨Or.inl h₁.1,Or.inl h₁.2⟩
  · exact ⟨Or.inr ⟨s,hs,_,he,hc,h₂.1⟩,Or.inr ⟨s,hs,_,he,hc,h₂.2⟩⟩

/-- Nonstandard ordered presentations, with arbitrary equivalent lists
of both failures handled by equality of the surviving graph. -/
theorem pa_pairs (hπ : Tiebreaking G (ρ []))
    (hr : ∀ a ∈ S, ∀ b ∈ ρ [] a t, Tiebreaking (G.without [b]) (ρ [b])) (hL : 0 < L) :
    ∃ A : Finset V, L * A.card ≤ 4*(Fintype.card V + S.card * L^3) ∧
      (∀ x ∈ A, G.adj x t) ∧
      ∀ s ∈ S, ∀ e ∈ ρ [] s t, cheap ρ S t L s e → ∀ f ∈ ρ [e] s t,
        ∀ F, G.without F = G.without [e,f] → Serves G A s t F := by
  obtain ⟨A,ha,hadj,h⟩ := pa_cover hπ hr hL
  refine ⟨A,ha,hadj,?_⟩
  intro s hs e he hc f hf F hd
  have hw := h _ hs _ (inside_two hπ hs he (hr s hs e he) hc hf)
  unfold Serves at hw ⊢
  rwa [hd]

end RestorableShortestPaths.InternalFaults

