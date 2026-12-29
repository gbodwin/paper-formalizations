import LocalError.PlusSix

noncomputable section
namespace LocalError.Network
open SimpleGraph Finset
variable {V : Type} {N : Network V} {s t : V} {H K T : Finset (Sym2 V)}

def weight (N : Network V) (H : Finset (Sym2 V)) : ℝ := ∑ e ∈ H, N.w e

def Connected (N : Network V) (T : Finset (Sym2 V)) : Prop :=
  ∀ s t : V, ∃ p : N.G.Walk s t, Uses T p

theorem weight_nn (N : Network V) (H : Finset (Sym2 V)) : 0 ≤ N.weight H :=
  sum_nonneg fun e _ => (N.pos e).le

theorem weight_mono (N : Network V) (h : H ⊆ K) : N.weight H ≤ N.weight K :=
  sum_le_sum_of_subset_of_nonneg h fun e _ _ => (N.pos e).le

variable [DecidableEq V]

theorem weight_union (N : Network V) (H K : Finset (Sym2 V)) :
    N.weight (H ∪ K) ≤ N.weight H + N.weight K := by
  have h := sum_union_inter (s₁ := H) (s₂ := K) (f := N.w)
  unfold weight
  exact (le_add_of_nonneg_right (weight_nn N (H ∩ K))).trans h.le

theorem list_weight (N : Network V) (l : List (Sym2 V)) :
    N.weight l.toFinset ≤ (l.map N.w).sum ∧ (l.Nodup → N.weight l.toFinset = (l.map N.w).sum) := by
  induction l with
  | nil => simp [weight]
  | cons e l ih =>
    simp only [List.toFinset_cons,List.map_cons,List.sum_cons,List.nodup_cons]
    by_cases h : e ∈ l
    · rw [insert_eq_of_mem (List.mem_toFinset.mpr h)]
      exact ⟨ih.1.trans (le_add_of_nonneg_left (N.pos e).le),fun hn => (hn.1 h).elim⟩
    · unfold weight
      rw [sum_insert (by simpa using h)]
      exact ⟨add_le_add le_rfl ih.1,fun hn => by rw [← ih.2 hn.2]; rfl⟩

theorem bypass_route (p : N.G.Walk s t) (h : Uses T p) :
    N.Route T s t (N.weight T) := by
  have hb : Uses T p.bypass := fun e he => h e (p.edges_bypass_sublist_edges.subset he)
  refine ⟨_,hb,?_⟩
  unfold cost
  rw [← (list_weight N _).2 p.bypass_isPath.isTrail.edges_nodup]
  exact weight_mono N (fun _ he => hb _ (List.mem_toFinset.mp he))

theorem Connected.bound (ht : N.Connected T) (p : N.G.Walk s t) (hs : N.Short p) :
    N.cost p ≤ N.weight T := by
  obtain ⟨q,hq⟩ := ht s t
  obtain ⟨r,_,hr⟩ := bypass_route q hq
  exact (hs r).trans hr

def mass (N : Network V) (T : Finset (Sym2 V)) (g : ℝ) (x : V) :=
  g + ∑ e ∈ T, if x ∈ e then N.w e else 0

theorem mass_ge (N : Network V) (T : Finset (Sym2 V)) (g : ℝ) (x : V) :
    g ≤ N.mass T g x := by
  apply le_add_of_nonneg_right
  exact sum_nonneg (fun e _ => by split; exacts [(N.pos e).le,le_rfl])

theorem mass_total [Fintype V] (N : Network V) (T : Finset (Sym2 V)) (g : ℝ) :
    (∑ x, N.mass T g x) ≤ Fintype.card V * g + 2*N.weight T := by
  unfold mass weight
  rw [sum_add_distrib,sum_comm,mul_sum]
  apply add_le_add
  · simp
  apply sum_le_sum
  intro e _
  induction e using Sym2.inductionOn with
  | _ u v =>
    rw [← sum_filter]
    have h : (univ.filter (fun x => x ∈ s(u,v))) ⊆ ({u,v} : Finset V) := by
      intro x hx
      simpa [Sym2.mem_iff] using (mem_filter.mp hx).2
    have hc : (univ.filter (fun x => x ∈ s(u,v))).card ≤ 2 :=
      (card_le_card h).trans ((card_insert_le _ _).trans (by simp))
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (N.pos _).le

end LocalError.Network
