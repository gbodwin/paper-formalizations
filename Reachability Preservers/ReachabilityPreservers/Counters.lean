import ReachabilityPreservers.Dynamic

namespace ReachabilityPreservers.Counters
open Finset
open scoped Classical
variable {V : Type*} [DecidableEq V] {G H U T : Graph V} {s v : V} {e f : V × V}

noncomputable def live (G : Graph V) (s : V) := G.filter (fun a => Reach G s a.1)

def count (s : V) (U : Graph V) (v : V) :=
  (U.filter (fun a => a.2 = v)).card + if v = s then 1 else 0

theorem pos : 0 < count s U v ↔ v = s ∨ ∃ a ∈ U, a.2 = v := by
  by_cases z : v = s <;> simp [count,z,card_pos,Finset.Nonempty]

theorem live_pos : 0 < count s (live G s) v ↔ Reach G s v := by
  rw [pos]
  constructor
  · rintro (rfl|⟨⟨a,b⟩,h,rfl⟩)
    · exact .refl
    exact (mem_filter.mp h).2.tail (mem_filter.mp h).1
  · intro h
    rcases h.cases_tail with eq|⟨u,r,h⟩
    · exact .inl eq
    exact .inr ⟨(u,v),mem_filter.mpr ⟨h,r⟩,rfl⟩

theorem decrement (h : f ∈ U) (s v : V) :
    count s (U.erase f) v + (if f.2 = v then 1 else 0) = count s U v := by
  unfold count
  rw [filter_erase]
  by_cases z : f.2 = v
  · rw [ite_eq_left z]
    have t := card_erase_add_one (mem_filter.mpr ⟨h,z⟩ : f ∈ U.filter (fun a => a.2 = v))
    omega
  · simp [z]

def queue (s : V) (e : V × V) (U : Graph V) :=
  U.filter fun a => a = e ∨ count s U a.1 = 0

theorem start (G : Graph V) (s : V) (e : V × V) :
    queue s e (live G s) = if e ∈ live G s then {e} else ∅ := by
  ext f
  have h (h : f ∈ live G s) : 0 < count s (live G s) f.1 := live_pos.mpr (mem_filter.mp h).2
  by_cases m : f ∈ live G s
  · simp [queue,m,(h m).ne']
    split <;> simp_all; grind
  · split <;> simp_all [queue]; grind

/-- The queue is stored lazily as adjacency iterators. No search for the
next unsupported vertex is needed. -/
theorem update (m : f ∈ queue s e U) :
    queue s e (U.erase f) = (queue s e U).erase f ∪
      (if count s U f.2 = 1 then (U.erase f).filter (fun a => a.1 = f.2) else ∅) := by
  ext a
  have h := decrement (mem_filter.mp m).1 s a.1
  by_cases eq : f.2 = a.1
  · simp only [eq,ite_true] at h
    simp only [queue,mem_filter,mem_erase,mem_union,eq]
    split <;> simp <;> grind
  · simp [queue,eq] at h ⊢
    split <;> simp [Ne.symm eq] <;> grind

inductive Run (s : V) (e : V × V) : Graph V → Graph V → ℕ → Prop
  | stop {U : Graph V} (done : queue s e U = ∅) : Run s e U U 0
  | step {f : V × V} {U T : Graph V} {n : ℕ} (pop : f ∈ queue s e U) (tail : Run s e (U.erase f) T n) :
      Run s e U T (n+1)

theorem total (s : V) (e : V × V) (U : Graph V) : ∃ T n, Run s e U T n := by
  rcases eq_empty_or_nonempty (queue s e U) with z|⟨f,h⟩
  · exact ⟨_,_,.stop z⟩
  obtain ⟨T,n,r⟩ := total s e (U.erase f)
  exact ⟨_,_,.step h r⟩
termination_by U.card
decreasing_by exact card_erase_lt_of_mem (mem_filter.mp h).1

theorem run_spec {n : ℕ} (r : Run s e U T n)
    (lo : live (G.erase e) s ⊆ U) (hi : U ⊆ G) :
    live (G.erase e) s ⊆ T ∧ T ⊆ G ∧ queue s e T = ∅ ∧ n + T.card = U.card := by
  induction r with
  | stop z => exact ⟨lo,hi,z,by simp⟩
  | @step f U T n p _ ih =>
    obtain ⟨m,a⟩ := mem_filter.mp p
    have l : live (G.erase e) s ⊆ U.erase f := by
      intro g hg
      refine mem_erase.mpr ⟨?_,lo hg⟩
      rintro rfl
      obtain ⟨b,w⟩ := mem_filter.mp hg
      have t := live_pos.mpr w
      rcases a with a|a
      · exact (mem_erase.mp b).1 a
      have d : 0 < count s U g.1 := by
        rw [pos] at t ⊢
        exact t.imp_right fun ⟨x,hx,y⟩ => ⟨x,lo hx,y⟩
      omega
    obtain ⟨x,y,z,c⟩ := ih l ((erase_subset _ _).trans hi)
    have := card_erase_add_one m
    exact ⟨x,y,z,by omega⟩

theorem exact_run {rank : V → ℕ} (dag : Ranked G rank) {n : ℕ}
    (r : Run s e (live G s) T n) :
    T = live (G.erase e) s ∧ n + T.card = (live G s).card := by
  have lo : live (G.erase e) s ⊆ live G s := by
    intro f hf
    obtain ⟨m,t⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨(mem_erase.mp m).2,liftReach (erase_subset _ _) t⟩
  obtain ⟨l,u,z,c⟩ := run_spec r lo (filter_subset _ _)
  have ht (a) (h : a ∈ T) : a ∈ G.erase e ∧ 0 < count s T a.1 := by
    have : ¬(a = e ∨ count s T a.1 = 0) := fun j => (show a ∉ queue s e T by simp [z]) (mem_filter.mpr ⟨h,j⟩)
    exact ⟨mem_erase.mpr ⟨fun k => this (.inl k),u h⟩,by omega⟩
  let A := (T.image Prod.snd) ∪ {s}
  have ha (x) : x ∈ A ↔ 0 < count s T x := by simp [A,pos]
  have stable : ∀ v ∈ A, Supported (G.erase e) s A v := by
    intro v hv
    rcases pos.mp ((ha _).mp hv) with rfl|⟨⟨a,b⟩,h,rfl⟩
    · exact .inl rfl
    exact .inr ⟨a,(ha _).mpr (ht _ h).2,(ht _ h).1⟩
  refine ⟨Subset.antisymm ?_ l,c⟩
  intro a h
  exact mem_filter.mpr ⟨(ht _ h).1,stable_reach (fun f hf => dag f (mem_erase.mp hf).2)
    stable _ ((ha _).mpr (ht _ h).2)⟩

theorem active_card (G : Graph V) (S : Finset V) :
    (active G S).card = ∑ s ∈ S, (live G s).card := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := S) (s := active G S)
    (fun x hx => (mem_product.mp (mem_filter.mp hx).1).1)]
  apply sum_congr rfl
  intro s hs
  have eq : (active G S).filter (fun x => x.1 = s) = {s} ×ˢ live G s := by
    ext ⟨a,b⟩
    by_cases h : a = s
    · simp [active,live,h,hs]
    simp [active,h,Ne.symm h]
  rw [eq,card_product,card_singleton,one_mul]

theorem trial {rank : V → ℕ} (dag : Ranked G rank) (e : V × V)
    (P : Graph V) (S : Finset V) (src : ∀ p ∈ P, p.1 ∈ S)
    (T : V → Graph V) (n : V → ℕ)
    (run : ∀ s ∈ S, Run s e (live G s) (T s) (n s)) :
    (∀ s ∈ S, T s = live (G.erase e) s) ∧
    (Preserves G (G.erase e) P ↔
       ∀ p ∈ P, 0 < count p.1 (live G p.1) p.2 → 0 < count p.1 (T p.1) p.2) ∧
    S.card + ∑ s ∈ S, n s = scans S [] G e := by
  have t (s) (h : s ∈ S) := exact_run dag (run s h)
  refine ⟨fun s h => (t s h).1,⟨?_,?_⟩,?_⟩
  · intro a p hp r
    rw [(t _ (src p hp)).1,live_pos]
    exact a.2 p hp (live_pos.mp r)
  · refine fun a => ⟨erase_subset _ _,fun p hp r => ?_⟩
    have z := a p hp (live_pos.mpr r)
    rwa [(t _ (src p hp)).1,live_pos] at z
  have z := card_sdiff_add_card_eq_card (active_mono (erase_subset e G) S)
  have q : (∑ s ∈ S, n s) + (active (G.erase e) S).card = (active G S).card := by
    rw [active_card,active_card,← sum_add_distrib]
    exact sum_congr rfl fun s h => by rw [← (t s h).1,(t s h).2]
  unfold scans
  omega

end ReachabilityPreservers.Counters
