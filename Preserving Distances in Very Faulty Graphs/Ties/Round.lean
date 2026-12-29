import Ties.Rule

namespace VeryFaulty.Source.Tie
open Finset
variable {V : Type} {R Q : Rel V} {sym : Bool} {F : Edges V}
  {s t x : V} {S T E J : Finset V} {a b c f L : ℕ}
  (π : Rule V)

theorem chosen (p : Best R s t a) : Best (π.pick R t) s t a :=
  ⟨π.realize p,fun _ q => p.2 (q.mono (fun _ _ h => π.sub h))⟩

theorem lift_path (p : Path R s t a) : ∃ b ≤ a, Path (π.pick R t) s t b := by
  obtain ⟨d,h,q⟩ := shortest p
  exact ⟨d,h,π.realize q⟩

def Endings (R : Rel V) (sym : Bool) (S : Finset V) (t : V) (E : Finset V) (f : ℕ) :=
  ∀ ⦃s⦄, s ∈ S → ∀ F : Edges V, F.card ≤ f →
    ∀ ⦃a⦄, Best (alive R sym F) s t (a+1) → Last (π.pick (alive R sym F) t) s t E a

theorem weaker (e : Endings π R sym S t E f) : Covers R sym S t E f := by
  intro s hs F hf a p
  obtain ⟨x,hx,q,r⟩ := e hs F hf p
  exact ⟨x,hx,q.mono (fun _ _ h => π.sub h),π.sub r⟩

variable [DecidableEq V]

theorem unchanged (pl : Plan (π.pick R t) S t T) (hs : s ∈ S)
    (p : Best (alive R sym F) s t (a+1))
    (h : ∀ e ∈ F, ¬internal sym t T (Near (π.pick R t) t 1 T) e) :
    Last (π.pick (alive R sym F) t) s t (Near (π.pick R t) t 1 T) a := by
  classical
  obtain ⟨U,sub,hu⟩ := pl.2.2 s hs
  let P := π.pick R t
  let A := alive R sym F
  have incl : ∀ ⦃x y⦄, x ∈ U → y ∈ insert t U → P x y → both P A x y := by
    intro x y hx hy e
    refine ⟨e,π.sub e,fun i hi hit => h i hi ⟨x,sub hx,y,?_,hit⟩⟩
    rcases mem_insert.mp hy with rfl|hy
    · exact .inr ⟨rfl,mem_filter.mpr ⟨sub hx,1,le_rfl,.step e (.nil _)⟩⟩
    · exact .inl (sub hy)
  obtain ⟨d,hd,best⟩ := shortest (p.1.mono (Q := R) (fun _ _ e => e.1))
  obtain ⟨m,hm,q,endp⟩ := hu.2.2.2 _ incl d (π.realize best)
  have := p.2 (q.mono (fun _ _ e => e.2))
  obtain rfl : m = a+1 := by omega
  obtain rfl : d = a+1 := by omega
  apply last_transfer (π.single R t) (π.persist best q (fun _ _ _ _ e => e.1))
  rcases endp with hz|⟨z,hz,w,e,k⟩
  · omega
  · exact ⟨z,mem_filter.mpr ⟨sub hz,1,le_rfl,.step k (.nil _)⟩,w.mono (fun _ _ h => h.1),e.1⟩

theorem charge (pl : Plan (π.pick R t) S t T) (hs : s ∈ S)
    (p : Best (alive R sym F) s t (a+1))
    (hn : ¬Last (π.pick (alive R sym F) t) s t (Near (π.pick R t) t 1 T) a) :
    (rest sym F t T (Near (π.pick R t) t 1 T)).card < F.card := by
  classical
  apply card_lt_card
  refine ⟨filter_subset _ _,?_⟩
  intro sub
  exact hn (unchanged π pl hs p (fun _ he => (mem_filter.mp (sub he)).2))

omit [DecidableEq V] in
theorem split (hs : s ∈ T) (ht : t ∉ T) (p : Best R s t (a+1))
    (hn : ¬Last (π.pick R t) s t E a) :
    ∃ x ∈ T, Suffix (π.pick R t) (prune (π.pick R t) t T E) s t x a := by
  have id (Q : Rel V) : alive Q false ∅ = Q := by
    funext x y
    simp [alive]
  have u := chosen π p
  have z := divergence (E := E) (F := ∅) (sym := false) hs ht
    (show Best (alive (π.pick R t) false ∅) s t (a+1) by rw [id]; exact u)
    (by rw [id]; exact hn)
  simp only [id] at z
  exact z

omit [DecidableEq V] in
/-- The very same prescribed suffix is selected in the reduced instance.
The smaller fault set may re-enable arcs, but none accessible from x. -/
theorem same_suffix (p : Best (alive R sym F) s t (a+1))
    (q : Path (π.pick (alive R sym F) t) s x b)
    (r : Path (prune (π.pick (alive R sym F) t) t T E) x t (c+1)) (eq : b+c = a) :
    let Q := alive (prune R t T E) sym (rest sym F t T E)
    Best Q x t (c+1) ∧ Path (both (π.pick (alive R sym F) t) (π.pick Q t)) x t (c+1) := by
  classical
  let A := alive R sym F
  let Q := alive (prune R t T E) sym (rest sym F t T E)
  have old := r.mono (Q := A) (fun _ _ h => π.sub h.1)
  have best := p.split (q.mono (fun _ _ h => π.sub h)) old (by omega)
  obtain ⟨hx,ht⟩ := ends old
  have inc : Inside Q A x :=
    fun _ _ _ v e => recover_step e (recover_path v hx ht).2 ht
  have bothp : Path (both (π.pick A t) Q) x t (c+1) := by
    apply r.mono
    intro y z h
    exact ⟨h.1,⟨(π.sub h.1).1,h.2⟩,fun _ m => (π.sub h.1).2 _ (mem_filter.mp m).1⟩
  exact ⟨⟨bothp.mono (fun _ _ h => h.2),fun _ w => best.2 (inside_path inc w)⟩,
    π.persist best bothp inc⟩

omit [DecidableEq V] in
theorem recurse {U : Finset V} (cov : Endings π (prune R t T E) sym U t J f)
    (p : Best (alive R sym F) s t (a+1)) (hx : x ∈ U)
    (r : Suffix (π.pick (alive R sym F) t) (prune (π.pick (alive R sym F) t) t T E) s t x a)
    (hc : (rest sym F t T E).card ≤ f) :
    Last (π.pick (alive R sym F) t) s t J a := by
  obtain ⟨b,c,q,z,eq⟩ := r
  obtain ⟨best,same⟩ := same_suffix π p q z eq
  obtain ⟨v,hv,m,he⟩ := last_transfer (π.single _ t)
    (same.mono (fun _ _ h => And.symm h)) (cov hx _ hc best)
  exact ⟨v,hv,eq ▸ q.join m,he⟩

end VeryFaulty.Source.Tie
