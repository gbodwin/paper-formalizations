import EpicFail.Greedy

noncomputable section
open scoped ENNReal
namespace EpicFail
variable {V : Type*} {E H C : Edges V} {w : Weight V} {e : Sym2 V}

theorem update_direct (he : e ∈ E) : update E w e ≤ w e := by
  induction e using Sym2.inductionOn with
  | _ x y => exact direct he

theorem update_anti (h : E ⊆ H) (w : Weight V) (e : Sym2 V) :
    update H w e ≤ update E w e := by
  induction e using Sym2.inductionOn with
  | _ x y => exact more_edges h

variable [DecidableEq V] {G : SimpleGraph V} {x y : V}

theorem trail_bound (p : G.Walk x y) (hn : p.edges.Nodup)
    (hs : p.edges.toFinset ⊆ E) : dist E w x y ≤ ∑ a ∈ p.edges.toFinset, w a := by
  induction p with
  | nil => simp
  | @cons u v z adj p ih =>
    rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hn
    rw [SimpleGraph.Walk.edges_cons, List.toFinset_cons] at hs ⊢
    rw [Finset.sum_insert (by simpa using hn.1)]
    obtain ⟨he,ht⟩ := Finset.insert_subset_iff.mp hs
    exact (triangle E w u v z).trans (add_le_add (direct he) (ih hn.2 ht))

/-- Replacing an edge in a trail by going out via the trail's endpoints. -/
theorem detour (p : G.Walk x y) (hn : p.edges.Nodup) (he : e ∈ p.edges.toFinset)
    (hs : p.edges.toFinset.erase e ⊆ E) :
    update E w e ≤ dist E w x y + ∑ a ∈ p.edges.toFinset.erase e, w a := by
  induction p with
  | nil => simp at he
  | @cons u v z adj p ih =>
    rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hn
    rw [SimpleGraph.Walk.edges_cons, List.toFinset_cons] at he hs ⊢
    have hne : s(u,v) ∉ p.edges.toFinset := by simpa using hn.1
    by_cases eq : s(u,v) = e
    · subst e
      rw [Finset.erase_insert hne] at hs ⊢
      rw [update_pair]
      refine (triangle E w u z v).trans (add_le_add le_rfl ?_)
      rw [dist_symm]
      exact trail_bound p hn.2 hs
    · rw [Finset.erase_insert_of_ne eq] at hs ⊢
      obtain ⟨hu,ht⟩ := Finset.insert_subset_iff.mp hs
      rw [Finset.sum_insert (fun h => hne (Finset.mem_erase.mp h).2), ← add_assoc]
      refine (ih hn.2 ((Finset.mem_insert.mp he).resolve_left (Ne.symm eq)) ht).trans
        (add_le_add ?_ le_rfl)
      refine (triangle E w v u z).trans ?_
      rw [add_comm,dist_symm E w v u]
      exact add_le_add le_rfl (direct hu)

/-- Every simple cycle of every simple graph on V is tested by its edge set. -/
def Cycle (C : Edges V) : Prop :=
  ∃ (G : SimpleGraph V) (x : V) (p : G.Walk x x), p.IsCycle ∧ p.edges.toFinset = C

theorem Cycle.bypass (hc : Cycle C) (he : e ∈ C) (hs : C.erase e ⊆ E) :
    update E w e ≤ ∑ a ∈ C.erase e, w a := by
  obtain ⟨G,x,p,hp,rfl⟩ := hc
  simpa using detour (w := w) p hp.isCircuit.isTrail.edges_nodup he hs

def Last (C : Edges V) (r : Sym2 V → ℕ) (e : Sym2 V) : Prop :=
  e ∈ C ∧ ∀ a ∈ C.erase e, r a < r e

abbrev Blocks (V : Type*) := Finset (Sym2 V × Sym2 V)

/-- Definition 5. Pairs use their unique orientation from latest to earlier. -/
def Double (H : Edges V) (r : Sym2 V → ℕ) (k : ℕ) (B : Blocks V) : Prop :=
  (∀ p ∈ B, p.1 ∈ H ∧ p.2 ∈ prior H r p.1) ∧
  ∀ C ⊆ H, Cycle C → ∀ e, Last C r e →
    (C.card ≤ 2*k → ∃ a ∈ C, (e,a) ∈ B) ∧
    (C.card ≤ k+1 → ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ (e,a) ∈ B ∧ (e,b) ∈ B)

def Hits (C F : Edges V) (k : ℕ) : Prop :=
  (C.card ≤ 2*k → 0 < (C ∩ F).card) ∧ (C.card ≤ k+1 → 1 < (C ∩ F).card)

theorem pack_blocks {r : Sym2 V → ℕ} {k f : ℕ}
    (cert : ∀ e ∈ H, ∃ F : Edges V, F ⊆ prior H r e ∧ F.card ≤ f ∧
      ∀ C ⊆ H, Cycle C → Last C r e → Hits C F k) :
    ∃ B, Double H r k B ∧ B.card ≤ f * H.card := by
  classical
  have all : ∀ e, ∃ F : Edges V, e ∈ H → F ⊆ prior H r e ∧ F.card ≤ f ∧
      ∀ C ⊆ H, Cycle C → Last C r e → Hits C F k := by
    intro e
    by_cases h : e ∈ H
    · obtain ⟨F,hF⟩ := cert e h
      exact ⟨F,fun _ => hF⟩
    · exact ⟨∅,fun he => (h he).elim⟩
  choose F hF using all
  let row := fun e => (F e).image (Prod.mk e)
  let B := H.biUnion row
  have put : ∀ e ∈ H, ∀ a ∈ F e, (e,a) ∈ B := fun e he a ha =>
    Finset.mem_biUnion.mpr ⟨e,he,Finset.mem_image.mpr ⟨a,ha,rfl⟩⟩
  refine ⟨B,⟨?_,?_⟩,?_⟩
  · intro p hp
    obtain ⟨e,he,h⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
    exact ⟨he,(hF e he).1 ha⟩
  · intro C hs hc e hl
    have he := hs hl.1
    obtain ⟨h1,h2⟩ := (hF e he).2.2 C hs hc hl
    constructor
    · intro h
      obtain ⟨a,ha⟩ := Finset.card_pos.mp (h1 h)
      obtain ⟨ha,ha'⟩ := Finset.mem_inter.mp ha
      exact ⟨a,ha,put e he a ha'⟩
    · intro h
      obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp (h2 h)
      obtain ⟨ha,ha'⟩ := Finset.mem_inter.mp ha
      obtain ⟨hb,hb'⟩ := Finset.mem_inter.mp hb
      exact ⟨a,ha,b,hb,ne,put e he a ha',put e he b hb'⟩
  · refine Finset.card_biUnion_le.trans ?_
    have h := H.sum_le_card_nsmul (fun e => (row e).card) f
      (fun e he => Finset.card_image_le.trans (hF e he).2.1)
    simpa [smul_eq_mul, mul_comm] using h

end EpicFail
