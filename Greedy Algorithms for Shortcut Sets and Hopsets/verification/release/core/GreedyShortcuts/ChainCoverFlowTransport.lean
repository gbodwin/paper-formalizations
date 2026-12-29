import GreedyShortcuts.ChainCoverFlowBuckets
import GreedyShortcuts.ChainCoverFlowReduction
import Mathlib.Data.Multiset.UnionInter

/-! The extractor moves path identifiers between packed vertex buckets.
Every earlier vertex assigned to an identifier can reach its current
location along positive-flow arcs. History lists are stored in reverse. -/
namespace GreedyShortcuts.ChainCoverFlow.Transport

open Finset DirectedPaths Buckets

variable {n k h : ℕ}

private def read {α : Type*} {m : ℕ} (a : Vector α m) (i : Fin m) : α := a[i.val]

private def write {α : Type*} {m : ℕ} (a : Vector α m) (i : Fin m) (x : α) : Vector α m :=
  a.set i.val x

private theorem read_write {α : Type*} {m : ℕ} (a : Vector α m) (i j : Fin m) (x : α) :
    read (write a i x) j = if j=i then x else read a j := by
  by_cases he : j=i
  · subst j
    simp [read,write]
  · have hv : i.val≠j.val := fun eq => he (Fin.ext eq.symm)
    simp [read,write,he,hv]

structure State (n k h : ℕ) where
  buckets : Vector (Slots (Fin k) (h+1)) n
  histories : Vector (List (Fin n)) k

namespace State

def atVertex (s : State n k h) (v : Fin n) : Slots (Fin k) (h+1) := read s.buckets v

def history (s : State n k h) (i : Fin k) : List (Fin n) := read s.histories i

def inventory (s : State n k h) : Multiset (Fin k) := ∑ v, (s.atVertex v).contents

def initial (source : Fin n) : State n k h where
  buckets := write (Vector.replicate n (Slots.empty (h+1))) source (Slots.ofList h (List.finRange k))
  histories := Vector.replicate k []

@[simp] theorem initial_at (source v : Fin n) :
    (initial (k:=k) (h:=h) source).atVertex v =
      if v=source then Slots.ofList h (List.finRange k) else Slots.empty (h+1) := by
  simp only [initial,atVertex,read_write]
  simp [read]

@[simp] theorem initial_history (source : Fin n) (i : Fin k) :
    (initial (h:=h) source).history i=[] := by simp [initial,history,read]

private theorem inventory_two (s : State n k h) {u v : Fin n} (hne : u≠v) :
    s.inventory = (s.atVertex u).contents+(s.atVertex v).contents+
      ∑ x∈(univ.erase u).erase v,(s.atVertex x).contents := by
  classical
  have hv : v∈(univ : Finset (Fin n)).erase u := by simp [hne.symm]
  unfold inventory
  rw [← Finset.sum_erase_add _ _ (mem_univ u),← Finset.sum_erase_add _ _ hv]
  ac_rfl

/-- The invariant contains the exact tokens and the paths needed for all
present and future claims. Each recorded vertex has at most one owner. -/
structure Correct (R : Fin n → Fin n → Prop) (s : State n k h) : Prop where
  tokens : s.inventory = (List.finRange k : Multiset (Fin k))
  reach : ∀ v i, i∈(s.atVertex v).contents → ∀ u∈s.history i, Reachable R u v
  reverseChains : ∀ i, (s.history i).Pairwise (fun u v => u≠v ∧ Reachable R v u)
  disjoint : ∀ i j, i≠j → ∀ v, v∈s.history i → v∈s.history j → False

theorem initial_correct (R : Fin n → Fin n → Prop) (source : Fin n) (hcap : k<2^(h+1)) :
    (initial (k:=k) (h:=h) source).Correct R := by
  classical
  constructor
  · unfold inventory
    have h (v : Fin n) : ((initial (k:=k) (h:=h) source).atVertex v).contents =
        if v=source then (List.finRange k : Multiset (Fin k)) else 0 := by
      by_cases he : v=source <;> simp [he,hcap]
    simp only [h,Finset.sum_ite_eq',mem_univ,ite_true]
  · simp
  · simp
  · simp

variable {R : Fin n → Fin n → Prop} {s : State n k h}

private theorem Correct.distinct_buckets (hs : s.Correct R) {u v : Fin n} (hne : u≠v)
    {i : Fin k} (hi : i∈(s.atVertex u).contents) (hj : i∈(s.atVertex v).contents) : False := by
  have h := congrArg (Multiset.count i) ((s.inventory_two hne).symm.trans hs.tokens)
  rw [Multiset.count_add,Multiset.count_add] at h
  have hone : Multiset.count i (List.finRange k : Multiset (Fin k))=1 :=
    Multiset.count_eq_one_of_mem (List.nodup_finRange k) (List.mem_finRange i)
  have hleft := Multiset.count_pos.mpr hi
  have hright := Multiset.count_pos.mpr hj
  omega

private theorem Correct.two_masses_le (hs : s.Correct R) {u v : Fin n} (hne : u≠v) :
    (s.atVertex u).contents.card+(s.atVertex v).contents.card≤k := by
  have hh := congrArg Multiset.card ((s.inventory_two hne).symm.trans hs.tokens)
  simp only [Multiset.card_add,Multiset.coe_card,List.length_finRange] at hh
  omega

private def register (s : State n k h) (v : Fin n) (i : Fin k) : State n k h :=
  let updated := v::s.history i
  {s with histories := write s.histories i updated}

private theorem register_history (s : State n k h) (v : Fin n) (i j : Fin k) :
    (s.register v i).history j = if j=i then v::s.history i else s.history j :=
  read_write _ _ _ _

private theorem Correct.register (hs : s.Correct R) {v : Fin n} {i : Fin k}
    (hi : i∈(s.atVertex v).contents) (hfresh : ∀ j, v∉s.history j) :
    (s.register v i).Correct R := by
  refine ⟨hs.tokens,?_,?_,?_⟩
  · intro w j hj x hx
    rw [register_history] at hx
    by_cases he : j=i
    · subst j
      rcases List.mem_cons.mp (by simpa only [ite_true,eq_self] using hx) with heq | hm
      · subst x
        by_cases hne : v=w
        · subst w
          exact reachable_refl _ _
        · exact (hs.distinct_buckets hne hi hj).elim
      · exact hs.reach w i hj _ hm
    · exact hs.reach w j hj x (by simpa [he] using hx)
  · intro j
    rw [register_history]
    by_cases he : j=i
    · subst j
      simp only [ite_true,eq_self,List.pairwise_cons]
      exact ⟨fun x hx => ⟨fun eq => hfresh i (eq ▸ hx),hs.reach v i hi x hx⟩,hs.reverseChains i⟩
    · simpa only [ite_eq_right he] using hs.reverseChains j
  · intro a b hab u ha hb
    rw [register_history] at ha hb
    by_cases ha' : a=i
    · subst a
      have hb' : b≠i := hab.symm
      rcases List.mem_cons.mp (by simpa only [ite_true,eq_self] using ha) with rfl | ha
      · exact hfresh b (by simpa [hb'] using hb)
      · exact hs.disjoint i b hab u ha (by simpa [hb'] using hb)
    · by_cases hb' : b=i
      · subst b
        rcases List.mem_cons.mp (by simpa only [ite_true,eq_self] using hb) with rfl | hb
        · exact hfresh a (by simpa [ha'] using ha)
        · exact hs.disjoint a i hab u (by simpa [ha'] using ha) hb
      · exact hs.disjoint a b hab u (by simpa [ha'] using ha) (by simpa [hb'] using hb)

/-- Record the vertex in one chain selected from the present tokens. -/
def claim (s : State n k h) (v : Fin n) : State n k h :=
  match (s.atVertex v).pick with
  | none => s
  | some i => s.register v i

/-- The counted pick uses the same identifier as the literal claim. -/
def claimCounted (s : State n k h) (v : Fin n) : State n k h × ℕ :=
  let p := (s.atVertex v).pickCounted
  (match p.1 with | none => s | some i => s.register v i,p.2+6)

theorem claimCounted_spec (s : State n k h) (v : Fin n) :
    (s.claimCounted v).1 = s.claim v ∧ (s.claimCounted v).2 = h+8 := by
  obtain ⟨hp,hw⟩ := (s.atVertex v).pickCounted_spec
  simp only [claimCounted,claim,hp,hw,and_self]

@[simp] theorem claim_at (s : State n k h) (v x : Fin n) :
    (s.claim v).atVertex x=s.atVertex x := by unfold claim; split <;> rfl

theorem Correct.claim (hs : s.Correct R) (v : Fin n) (hfresh : ∀ j, v∉s.history j) :
    (s.claim v).Correct R := by
  unfold State.claim
  split
  · exact hs
  · rename_i i hi
    exact hs.register ((s.atVertex v).pick_sound i hi) hfresh

theorem claim_preserves_other (s : State n k h) {v x : Fin n} (hne : x≠v) (i : Fin k) :
    x∈(s.claim v).history i ↔ x∈s.history i := by
  unfold claim
  split
  · rfl
  · rw [register_history]
    split
    · rename_i he
      subst i
      simp [hne]
    · rfl

theorem claim_records (s : State n k h) (v : Fin n) (hfresh : ∀ j, v∉s.history j) :
    (∃ i, v∈(s.claim v).history i) ↔ 0<(s.atVertex v).contents.card := by
  unfold claim
  split
  · rename_i he
    have hz := (s.atVertex v).pick_empty.mp he
    simp [hz,hfresh]
  · rename_i i hi
    have hm := (s.atVertex v).pick_sound i hi
    refine ⟨fun _ => Multiset.card_pos.mpr (fun hz => by simp [hz] at hm),fun _ => ⟨i,?_⟩⟩
    simp [register_history]

/-- Move an exact number of identifiers using a split and a merge. -/
def move (s : State n k h) (u v : Fin n) (q : ℕ) (hq : q≤(s.atVertex u).contents.card) : State n k h :=
  let part := split (s.atVertex u) q hq
  let destination := merge part.1 (s.atVertex v)
  let buckets := write s.buckets u part.2
  {s with buckets := write buckets v destination}

/-- The same move with visits charged for splitting and merging slots.
The fixed charge covers both table reads, both writes and local dispatch. -/
def moveCounted (s : State n k h) (u v : Fin n) (q : ℕ)
    (hq : q≤(s.atVertex u).contents.card) : State n k h × ℕ :=
  let split := splitCounted (s.atVertex u) q hq
  let destination := merge split.1.1 (s.atVertex v)
  let buckets := write s.buckets u split.1.2
  ({s with buckets := write buckets v destination},split.2+(h+2)+8)

theorem moveCounted_spec (s : State n k h) (u v : Fin n) (q : ℕ)
    (hq : q≤(s.atVertex u).contents.card) :
    let out := s.moveCounted u v q hq
    out.1 = s.move u v q hq ∧ out.2 ≤ 4*h+15 := by
  obtain ⟨he,hw⟩ := splitCounted_spec (s.atVertex u) q hq
  constructor
  · simp only [moveCounted,move,he]
  · change (splitCounted (s.atVertex u) q hq).2+(h+2)+8 ≤ 4*h+15
    omega

theorem move_at (s : State n k h) {u v : Fin n} (hne : u≠v) (q : ℕ)
    (hq : q≤(s.atVertex u).contents.card) (w : Fin n) :
    (s.move u v q hq).atVertex w = if w=u then (split (s.atVertex u) q hq).2
      else if w=v then merge (split (s.atVertex u) q hq).1 (s.atVertex v) else s.atVertex w := by
  simp only [move,atVertex,read_write]
  by_cases hwu : w=u
  · subst w
    simp [hne]
  · simp [hwu]

@[simp] theorem move_history (s : State n k h) (u v : Fin n) (q : ℕ)
    (hq : q≤(s.atVertex u).contents.card) (i : Fin k) : (s.move u v q hq).history i=s.history i := rfl

private theorem Correct.move_merge (hs : s.Correct R) {u v : Fin n} (hne : u≠v) (hcap : k<2^(h+1))
    (q : ℕ) (hq : q≤(s.atVertex u).contents.card) :
    (merge (split (s.atVertex u) q hq).1 (s.atVertex v)).contents =
      (split (s.atVertex u) q hq).1.contents+(s.atVertex v).contents := by
  obtain ⟨hp,_⟩ := split_spec (s.atVertex u) q hq
  apply merge_spec
  rw [hp]
  exact (Nat.add_le_add_right hq _).trans_lt ((hs.two_masses_le hne).trans_lt hcap)

theorem move_mass_source (s : State n k h) {u v : Fin n} (hne : u≠v) (q : ℕ)
    (hq : q≤(s.atVertex u).contents.card) :
    ((s.move u v q hq).atVertex u).contents.card=(s.atVertex u).contents.card-q := by
  rw [move_at _ hne]
  simpa only [eq_self,ite_true] using split_remaining (s.atVertex u) q hq

theorem Correct.move_mass_target (hs : s.Correct R) {u v : Fin n} (hne : u≠v) (hcap : k<2^(h+1))
    (q : ℕ) (hq : q≤(s.atVertex u).contents.card) :
    ((s.move u v q hq).atVertex v).contents.card=(s.atVertex v).contents.card+q := by
  rw [move_at _ hne]
  obtain ⟨hp,_⟩ := split_spec (s.atVertex u) q hq
  simp only [hne.symm,ite_false,eq_self,ite_true,hs.move_merge hne hcap q hq,Multiset.card_add,hp,Nat.add_comm]

structure ExactTransfer (s t : State n k h) (u v : Fin n) (moved : Multiset (Fin k)) : Prop where
  source : moved+(t.atVertex u).contents = (s.atVertex u).contents
  target : (t.atVertex v).contents = moved+(s.atVertex v).contents
  others : ∀ w, w≠u → w≠v → (t.atVertex w).contents = (s.atVertex w).contents
  histories : ∀ i, t.history i = s.history i

theorem Correct.pair_mass_le (hs : s.Correct R) {u v : Fin n} (hne : u≠v) :
    (s.atVertex u).contents.card+(s.atVertex v).contents.card ≤ k :=
  hs.two_masses_le hne

theorem Correct.exactTransfer (hs : s.Correct R) {t : State n k h} {u v : Fin n}
    {moved : Multiset (Fin k)} (hne : u≠v) (hedge : R u v) (step : ExactTransfer s t u v moved) :
    t.Correct R := by
  classical
  have hfrom (i : Fin k) : (i∈moved ∨ i∈(t.atVertex u).contents) → i∈(s.atVertex u).contents := by
    intro hi
    rw [← step.source,Multiset.mem_add]
    exact hi
  refine ⟨?_,?_,fun i => by simpa only [step.histories] using hs.reverseChains i,?_⟩
  · rw [← hs.tokens,t.inventory_two hne,s.inventory_two hne,step.target]
    have hrest : (∑ w∈(univ.erase u).erase v,(t.atVertex w).contents) =
        ∑ w∈(univ.erase u).erase v,(s.atVertex w).contents := by
      apply Finset.sum_congr rfl
      intro w hw
      exact step.others w (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1 (Finset.mem_erase.mp hw).1
    rw [hrest,← step.source]
    ac_rfl
  · intro w i hi x hx
    rw [step.histories] at hx
    by_cases hwu : w=u
    · subst w
      exact hs.reach u i (hfrom i (Or.inr hi)) x hx
    · by_cases hwv : w=v
      · subst w
        rw [step.target,Multiset.mem_add] at hi
        rcases hi with hleft | hright
        · exact reachable_trans (hs.reach u i (hfrom i (Or.inl hleft)) x hx) (reachable_edge hedge)
        · exact hs.reach v i hright x hx
      · rw [step.others w hwu hwv] at hi
        exact hs.reach w i hi x hx
  · intro i j hij w hi hj
    rw [step.histories] at hi hj
    exact hs.disjoint i j hij w hi hj

theorem Correct.move (hs : s.Correct R) {u v : Fin n} (hne : u≠v) (hedge : R u v) (hcap : k<2^(h+1))
    (q : ℕ) (hq : q≤(s.atVertex u).contents.card) : (s.move u v q hq).Correct R := by
  let part := split (s.atVertex u) q hq
  have hm := hs.move_merge hne hcap q hq
  apply hs.exactTransfer hne hedge (moved := part.1.contents)
  refine ⟨?_,?_,?_,fun i => s.move_history u v q hq i⟩
  · simpa [move_at _ hne,part] using (split_spec (s.atVertex u) q hq).2
  · simp only [move_at _ hne,hne.symm,ite_false,eq_self,ite_true,hm,part]
  · intro w hwu hwv
    simp [move_at _ hne,hwu,hwv]

structure ClaimResult (R : Fin n → Fin n → Prop) (v : Fin n) (s t : State n k h) : Prop where
  correct : t.Correct R
  buckets : ∀ w, (t.atVertex w).contents = (s.atVertex w).contents
  others : ∀ i w, w≠v → (w∈t.history i ↔ w∈s.history i)
  recorded : (∃ i, v∈t.history i) ↔ 0 < (s.atVertex v).contents.card

theorem noClaim (hs : s.Correct R) (v : Fin n) (hEmpty : (s.atVertex v).contents = 0)
    (hFresh : ∀ i, v∉s.history i) : ClaimResult R v s s := by
  refine ⟨hs,fun _ => rfl,fun _ _ _ => Iff.rfl,?_⟩
  simp [hEmpty,hFresh]

private theorem Correct.sameTables (hs : s.Correct R) {t : State n k h}
    (hBuckets : ∀ w, (t.atVertex w).contents = (s.atVertex w).contents)
    (hHistory : ∀ i, t.history i = s.history i) : t.Correct R := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [inventory,hBuckets] using hs.tokens
  · intro v i hi u hu
    rw [hBuckets] at hi
    rw [hHistory] at hu
    exact hs.reach v i hi u hu
  · intro i
    simpa only [hHistory] using hs.reverseChains i
  · intro i j hij v hi hj
    rw [hHistory] at hi hj
    exact hs.disjoint i j hij v hi hj

/-- The chosen token for a vertex can be any present identifier. -/
theorem claimToken (hs : s.Correct R) {t : State n k h} {v : Fin n} {token : Fin k}
    (hPresent : token∈(s.atVertex v).contents) (hFresh : ∀ i, v∉s.history i)
    (hBuckets : ∀ w, (t.atVertex w).contents = (s.atVertex w).contents)
    (hHistory : ∀ i, t.history i = if i=token then v::s.history token else s.history i) :
    ClaimResult R v s t := by
  have hCorrect := (hs.register hPresent hFresh).sameTables hBuckets
    (fun i => (hHistory i).trans (register_history s v token i).symm)
  refine ⟨hCorrect,hBuckets,?_,?_⟩
  · intro i w hne
    by_cases he : i=token <;> simp [hHistory,he,hne]
  · have hPos : 0 < (s.atVertex v).contents.card :=
      Multiset.card_pos.mpr (fun hz => by simp [hz] at hPresent)
    exact ⟨fun _ => hPos,fun _ => ⟨token,by simp [hHistory]⟩⟩

theorem Correct.claimResult (hs : s.Correct R) (v : Fin n) (hFresh : ∀ i, v∉s.history i) :
    ClaimResult R v s (s.claim v) :=
  ⟨hs.claim v hFresh,fun w => by simp,fun i _ hne => s.claim_preserves_other hne i,
    s.claim_records v hFresh⟩

end State

end GreedyShortcuts.ChainCoverFlow.Transport
