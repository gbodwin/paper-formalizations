import VeryFaulty.Prune
namespace VeryFaulty.Source
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {R : Rel V} {s t : V} {S E T : Finset V}
    {F : Edges V} {sym : Bool} {d a f L k : ℕ}

def Covers (R : Rel V) (sym : Bool) (S : Finset V) (t : V) (E : Finset V) (f : ℕ) :=
  ∀ ⦃s⦄, s ∈ S → ∀ F : Edges V, F.card ≤ f →
    ∀ ⦃a⦄, Best (alive R sym F) s t (a+1) → Last (alive R sym F) s t E a

def Plan (R : Rel V) (S : Finset V) (t : V) (T : Finset V) : Prop :=
  t ∉ T ∧ (∀ L, (Near R t L T).card ≤ S.card*L) ∧
  ∀ s ∈ S, ∃ U ⊆ T, Spine R s t U

omit [Fintype V] in
theorem plan (R : Rel V) (S : Finset V) (t : V) : ∃ T, Plan R S t T := by
  classical
  choose U hu using fun s => spine R s t
  refine ⟨S.biUnion U,?_,?_,fun s hs => ⟨_,subset_biUnion_of_mem U hs,hu s⟩⟩
  · intro h
    obtain ⟨s,_,ht⟩ := mem_biUnion.mp h
    exact (hu s).1 ht
  intro L
  have sub : Near R t L (S.biUnion U) ⊆ S.biUnion (fun s => Near R t L (U s)) := by
    intro x hx
    obtain ⟨h,p⟩ := mem_filter.mp hx
    obtain ⟨s,hs,hx⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨s,hs,mem_filter.mpr ⟨hx,p⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le_card_mul _ _ _ (fun i _ => (hu i).2.2.1 L))

omit [Fintype V] in
theorem unaffected (pl : Plan R S t T) (hs : s ∈ S) (p : Best (alive R sym F) s t (a+1))
    (h : ∀ e ∈ F, ¬internal sym t T (Near R t 1 T) e) :
    Last (alive R sym F) s t (Near R t 1 T) a := by
  classical
  obtain ⟨U,sub,hu⟩ := pl.2.2 s hs
  have incl : ∀ ⦃x y⦄, x ∈ U → y ∈ insert t U → R x y → alive R sym F x y := by
    intro x y hx hy hxy
    refine ⟨hxy,fun e he hit => h e he ⟨x,sub hx,y,?_,hit⟩⟩
    rcases mem_insert.mp hy with rfl|hy
    · exact .inr ⟨rfl,mem_filter.mpr ⟨sub hx,1,le_rfl,.step hxy (.nil _)⟩⟩
    · exact .inl (sub hy)
  obtain ⟨b,hb,q,hq⟩ := hu.2.2.2 _ incl _ (p.1.mono (fun _ _ h => h.1))
  have := p.2 q
  rcases hq with hz|⟨x,hx,r,e,he⟩
  · omega
  · exact ⟨x,mem_filter.mpr ⟨sub hx,1,le_rfl,.step he (.nil _)⟩,
      by rwa [show a = b-1 by omega],e⟩

omit [Fintype V] in
theorem charged (pl : Plan R S t T) (hs : s ∈ S) (p : Best (alive R sym F) s t (a+1))
    (hn : ¬ Last (alive R sym F) s t (Near R t 1 T) a) :
    (rest sym F t T (Near R t 1 T)).card < F.card := by
  classical
  apply card_lt_card
  refine ⟨filter_subset _ _,?_⟩
  intro sub
  exact hn (unaffected pl hs p (fun _ he => (mem_filter.mp (sub he)).2))

omit [Fintype V] [DecidableEq V] in
theorem recurse {J U : Finset V} {x : V}
    (cov : Covers (prune R t T E) sym U t J f)
    (p : Best (alive R sym F) s t (a+1)) (hx : x ∈ U)
    (r : Suffix (alive R sym F) (alive (prune R t T E) sym F) s t x a)
    (hc : (rest sym F t T E).card ≤ f) :
    Last (alive R sym F) s t J a := by
  classical
  obtain ⟨b,c,q,z,eq⟩ := r
  obtain ⟨hx',ht⟩ := ends z
  let Q := alive (prune R t T E) sym (rest sym F t T E)
  have hp : Best Q x t (c+1) := by
    refine ⟨z.mono (fun _ _ e => ⟨e.1,fun _ h => e.2 _ (mem_filter.mp h).1⟩),?_⟩
    intro d g
    have := p.2 (q.join (recover_path g hx' ht).1)
    omega
  obtain ⟨v,hv,m,he⟩ := cov hx _ hc hp
  obtain ⟨m',hv'⟩ := recover_path m hx' ht
  exact ⟨v,hv,eq ▸ q.join m',recover_step he hv' ht⟩

theorem round (pl : Plan R S t T) (sym : Bool) (hL : 0 < L)
    (hk : Fintype.card (Scenario V (f+1)) < 2^k) :
    ∃ U : Finset V, U.card ≤ S.card*L + (Fintype.card V/L+1)*k ∧
      ∀ J, Covers (prune R t T (Near R t 1 T)) sym U t J f →
        Covers R sym S t (Near R t 1 T ∪ J) (f+1) := by
  classical
  let E := Near R t 1 T
  let Q := prune R t T E
  let A := fun (s : V) (F : Edges V) => candidates (alive R sym F) (alive Q sym F) s t
  obtain ⟨W,hw,hitW⟩ := hitting (fun z => A z.1 (readFaults z)) L k hL hk
    (Fintype.card_pos_iff.mpr ⟨t⟩)
  let U := Near R t L T ∪ W
  refine ⟨U,(card_union_le _ _).trans (Nat.add_le_add (pl.2.1 L) hw),?_⟩
  intro J cov s hs F hc a p
  by_cases hn : Last (alive R sym F) s t E a
  · obtain ⟨x,hx,q,e⟩ := hn
    exact ⟨x,mem_union_left _ hx,q,e⟩
  have n : (rest sym F t T E).card ≤ f := by have := charged pl hs p hn; unfold E; omega
  have st : s ∈ T := by
    obtain ⟨B,hb,sp⟩ := pl.2.2 _ hs
    exact hb (sp.2.1 a (p.1.mono (fun _ _ h => h.1)) (best_tail p).1)
  obtain ⟨x,hx,b,c,q,r,eq⟩ := divergence st pl.1 p hn
  have use : ∃ y ∈ U, Suffix (alive R sym F) (alive Q sym F) s t y a := by
    by_cases h : c+1 ≤ L
    · exact ⟨x,mem_union_left _ (mem_filter.mpr ⟨hx,_,h,r.mono (fun _ _ e => e.1.1)⟩),b,c,q,r,eq⟩
    have large : L ≤ (A s F).card := (Nat.le_of_not_ge h).trans
      (many (fun _ _ e => ⟨e.1.1,e.2⟩) p q r eq)
    obtain ⟨z,hz,hf⟩ := encode s F hc
    have hA : L ≤ (A z.1 (readFaults z)).card := by rw [hz,hf]; exact large
    obtain ⟨y,hy,hc'⟩ := hitW z hA
    change y ∈ A z.1 (readFaults z) at hc'
    rw [hz,hf] at hc'
    obtain ⟨d,hd,hu⟩ := (mem_filter.mp hc').2
    have he : d = a := by have := p.2 hd.1; have := hd.2 p.1; omega
    exact ⟨y,mem_union_right _ hy,he ▸ hu⟩
  obtain ⟨y,hy,hr⟩ := use
  obtain ⟨v,hv,m,e⟩ := recurse cov p hy hr n
  exact ⟨v,mem_union_right _ hv,m,e⟩

end VeryFaulty.Source
