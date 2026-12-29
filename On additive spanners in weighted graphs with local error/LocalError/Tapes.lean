import LocalError.TapeLaw
namespace LocalError.Bernoulli
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {t k : ℕ} {vs : List V}

def horizon (n t k : ℕ) := 2*(n*min k t+t)

abbrev Tape (V : Type) [Fintype V] (t k : ℕ) :=
  Fin (horizon (Fintype.card V) t k) → V → Fin t

def passed (V : Type) [Fintype V] [DecidableEq V] (t k : ℕ) :=
  event (pool V (cut t k)) (horizon (Fintype.card V) t k) (pool V (cut t k))

def picked (vs : List V) (f : Tape V t k) : Finset V := (sampleTape vs k f).chosen.toFinset

theorem halfPass (k : ℕ) (ht : 0 < t) (hn : 0 < Fintype.card V) :
    Fintype.card (Tape V t k) ≤ 2*(passed V t k).card := by
  have h := drawBudget V (cut t k) ht hn (horizon (Fintype.card V) t k)
  rw [cut_card] at h
  have he : 0 < Fintype.card V * min k t + t := by omega
  simpa [Tape,Fintype.card_fun,passed] using
    enough (pool V (cut t k)) (horizon (Fintype.card V) t k) _ he le_rfl
      (by simpa [Fintype.card_fun] using h)

theorem passed_live (k : ℕ) (ht : 0 < t) (hn : 0 < Fintype.card V) :
    (passed V t k).Nonempty := by
  have he := halfPass k ht hn
  have hp : 0 < Fintype.card (Tape V t k) := by
    simp only [Tape,Fintype.card_fun,Fintype.card_fin]
    positivity
  exact card_pos.mp (Nat.pos_of_mul_pos_left (hp.trans_le he))

theorem bounded (hd : vs.Nodup) (hv : vs.toFinset = univ) (f : Tape V t k)
    (h : f ∈ passed V t k) :
    (picked vs f).card ≤ Fintype.card V*min k t/t := by
  obtain ⟨a,ha,he⟩ := event_mem.mp h
  obtain ⟨hl,_,hs⟩ := sample_spec vs hd hv k f
  have hc := rootBudget ha
  rw [cut_card] at hc
  rw [picked,(hs a (hl.trans he)).2.2]
  exact hc

theorem paid (hd : vs.Nodup) (hv : vs.toFinset = univ) (f : Tape V t k) :
    operations (sampleTape vs k f) ≤ 3 + (3*Fintype.card V+1)*horizon (Fintype.card V) t k := by
  have h := (work vs k f).2.2.2.2
  rwa [← List.toFinset_card_of_nodup hd,hv,card_univ] at h

theorem singleTape (hd : vs.Nodup) (hv : vs.toFinset = univ)
    (A : Finset V) (ht : 0 < t) (hn : 0 < Fintype.card V) (ha : t ≤ A.card*k) :
    ∃ X ⊆ passed V t k, (passed V t k).card ≤ 5*X.card ∧
      ∀ f ∈ X, ¬ Disjoint A (picked vs f) := by
  have hi := clippedSingle (cut_card t k) A ht hn ha
  refine ⟨_,?_,fair (live V _ ht hn) (filter_subset _ _) _ hi _,?_⟩
  · exact biUnion_subset_biUnion_of_subset_left _ (filter_subset _ _)
  intro f hf
  obtain ⟨a,ha',he⟩ := event_mem.mp hf
  obtain ⟨hl,_,hs⟩ := sample_spec vs hd hv k f
  rw [picked,(hs a (hl.trans he)).2.2]
  exact (mem_filter.mp ha').2

theorem bothTape (hd : vs.Nodup) (hv : vs.toFinset = univ)
    (A C : Finset V) (ht : 0 < t) (hn : 0 < Fintype.card V)
    (ha : t ≤ 2*(A.card*k)) (hc : t ≤ 2*(C.card*k)) (hcap : 2*t ≤ Fintype.card V*k) :
    ∃ X ⊆ passed V t k, (passed V t k).card ≤ 81*X.card ∧
      ∀ f ∈ X, (¬ Disjoint A (picked vs f)) ∧ ¬ Disjoint C (picked vs f) := by
  have hi := clippedBoth (cut_card t k) A C ht hn ha hc hcap
  have sub : hits (hits (pool V (cut t k)) (cut t k) A) (cut t k) C ⊆ pool V (cut t k) :=
    (filter_subset _ _).trans (filter_subset _ _)
  refine ⟨_,?_,fair (live V _ ht hn) sub _ hi _,?_⟩
  · exact biUnion_subset_biUnion_of_subset_left _ sub
  intro f hf
  obtain ⟨a,ha',he⟩ := event_mem.mp hf
  obtain ⟨hl,_,hs⟩ := sample_spec vs hd hv k f
  rw [picked,(hs a (hl.trans he)).2.2]
  exact ⟨(mem_filter.mp (mem_filter.mp ha').1).2,(mem_filter.mp ha').2⟩

end LocalError.Bernoulli
