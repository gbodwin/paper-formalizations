import Amplification.Canonical
import Amplification.Size
open SimpleGraph Finset
namespace Amplification
open scoped Classical
noncomputable section

/-- Each batch is a matching between terminal slots. Blocks are disjoint globally. -/
structure Blocks {V : Type*} (G : SimpleGraph V) (T : Finset V) (J R B : Type) where
  src : J → R → T
  dst : J → R → T
  left : ∀ j, Function.Injective (src j)
  right : ∀ j, Function.Injective (dst j)
  edge : J × R × B ↪ Sym2 V
  forced : ∀ j r b, Requires G (src j r).val (dst j r).val (edge (j,r,b))

namespace Product
variable {V : Type*} {k : ℕ} {T : Finset V} {G : SimpleGraph V}

lemma copied_equal {i i' : Fin k} {c : Context T i} {c' : Context T i'}
    {e e' : Sym2 V} (h : Sym2.map (copy i c) e = Sym2.map (copy i' c') e') :
    i = i' ∧ e = e' ∧ ∀ j : Fin k, ∀ hj : j ≠ i, ∀ hj' : j ≠ i', c ⟨j,hj⟩ = c' ⟨j,hj'⟩ := by
  have aux (x y : V) (he : copy i c x = copy i' c' y) :
      i = i' ∧ x = y ∧ ∀ j : Fin k, ∀ hj : j ≠ i, ∀ hj' : j ≠ i', c ⟨j,hj⟩ = c' ⟨j,hj'⟩ := by
    have hl : i.val*k = i'.val*k := congrArg (lay T k).level he
    have hi := Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt i.isLt) hl)
    subst i'
    refine ⟨rfl,?_,?_⟩
    · simpa only [copy_x] using congrArg (fun w => (lay T k).x w i) he
    · intro j hj _
      apply Subtype.ext
      simpa only [copy_off _ _ _ j hj] using congrArg (fun w => (lay T k).x w j) he
  induction e using Sym2.inductionOn with
  | _ x y =>
    induction e' using Sym2.inductionOn with
    | _ z w =>
      rw [Sym2.map_mk,Sym2.map_mk,Sym2.eq_iff] at h
      rcases h with ⟨a,b⟩|⟨a,b⟩
      · exact ⟨(aux _ _ a).1,Sym2.eq_iff.mpr (.inl ⟨(aux _ _ a).2.1,(aux _ _ b).2.1⟩),
          (aux _ _ a).2.2⟩
      · exact ⟨(aux _ _ a).1,Sym2.eq_iff.mpr (.inr ⟨(aux _ _ a).2.1,(aux _ _ b).2.1⟩),
          (aux _ _ a).2.2⟩

lemma survives (hk : 0 < k) {u v : Fin k → T}
    (hr : ∀ i, G.Reachable (vec u i) (vec v i))
    (hc : TwoColor G) {H : SimpleGraph (Node T k)} (sub : H ≤ graph G T k)
    (hs : H.edist (first hk u) (last hk v) ≤
      (graph G T k).edist (first hk u) (last hk v) + ↑(2*k-1 : ℕ)) :
    ∃ i, ∀ e, Requires G (vec u i) (vec v i) e → Sym2.map (lift u v i) e ∈ H.edgeSet := by
  obtain ⟨p,hp⟩ := canonical hk u v hr
  rw [← p.reachable.coe_dist_eq_edist,exact_distance hk u v hr,← Nat.cast_add] at hs
  have hw := edist_ne_top_iff_reachable.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hs)
  obtain ⟨w,he⟩ := hw.exists_walk_length_eq_edist
  rw [← he, ENat.natCast_le_natCast] at hs
  apply Layout.detour (fun _ _ e => step (sub e)) hc w _ (copies hk u v)
  change 0 + w.length < (k-1)*k + _ + 2*k
  omega

end Product
open Product
namespace Blocks
variable {V : Type*} {G : SimpleGraph V} {T : Finset V} {J R B : Type}
    (D : Blocks G T J R B) {k : ℕ}
abbrev Token (J R : Type) (k : ℕ) := J × (Fin k → R)
def start (q : Token J R k) := D.src q.1 ∘ q.2
def finish (q : Token J R k) := D.dst q.1 ∘ q.2
def demand (hk : 0 < k) (q : Token J R k) :=
  (first hk (D.start q),last hk (D.finish q))

def charge (i : Fin k) (q : Token J R k) (b : B) :=
  Sym2.map (lift (D.start q) (D.finish q) i) (D.edge (q.1,q.2 i,b))

lemma no_collision (l : Token J R k → Fin k) :
    Function.Injective (fun z : Token J R k × B => D.charge (l z.1) z.1 z.2) := by
  rintro ⟨⟨j,r⟩,b⟩ ⟨⟨j',r'⟩,b'⟩ he
  obtain ⟨hi,he,hc⟩ := copied_equal he
  simp only [Prod.mk.injEq] at *
  have he' := D.edge.injective he
  simp only [Prod.mk.injEq] at he'
  obtain ⟨rfl,hr,rfl⟩ := he'
  suffices r = r' by subst r'; simp
  funext a
  by_cases h : a = l (j,r)
  · rw [h,hr,hi]
  have eq := hc a h (hi ▸ h)
  simp only [context,start,finish,Function.comp_apply,hi] at eq
  split at eq
  · exact D.right j eq
  · exact D.left j eq

variable [Fintype J] [Fintype R] [Fintype B] [Nonempty B]

def pairs (hk : 0 < k) := univ.image (D.demand hk)

omit [Fintype B] [Nonempty B] in
lemma demand_count (hk : 0 < k) :
    (D.pairs hk).card ≤ Fintype.card J * Fintype.card R ^ k := by
  apply card_image_le.trans
  simp [Token]

/-- Full amplification inequality for disjoint blocks of required edges in matchings. -/
theorem amplify [Fintype V] (hk : 0 < k) (hc : TwoColor G)
    (H : SimpleGraph (Node T k)) (hs : Spans (graph G T k) H (D.pairs hk) (2*k-1)) :
    Fintype.card J * Fintype.card R ^ k * Fintype.card B ≤ H.edgeFinset.card := by
  have good (q : Token J R k) : ∃ i : Fin k, ∀ b, D.charge i q b ∈ H.edgeSet := by
    have hr (i : Fin k) : G.Reachable (vec (D.start q) i) (vec (D.finish q) i) :=
      (D.forced q.1 (q.2 i) (Classical.arbitrary B)).1
    obtain ⟨i,hi⟩ := survives hk hr hc hs.1
      (hs.2 (D.demand hk q) (mem_image_of_mem _ (mem_univ _)))
    exact ⟨i,fun b => hi _ (D.forced q.1 (q.2 i) b)⟩
  choose l hl using good
  let f (z : Token J R k × B) := D.charge (l z.1) z.1 z.2
  have count : (univ : Finset (Token J R k × B)).card ≤ H.edgeFinset.card :=
    card_le_card_of_injOn f (fun z _ => mem_edgeFinset.mpr (hl z.1 z.2))
      (D.no_collision l).injOn
  simpa only [card_univ,Token,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] using count
end Blocks
end
end Amplification
