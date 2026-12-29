import VFTEmulators.ChronoTie
namespace VFTEmulators.Chrono
open Finset VFTEmulators.Inter Live Length
open scoped Classical
noncomputable section
variable {V B : Type} [DecidableEq V] [DecidableEq B] [Fintype V] {S : Graph V} {k : ℕ}
  (D : View B S k) (τ : ℕ) {j b d : ℕ}

def localWords (h : List (Sym2 V)) (b j : ℕ) (uv : V × V) :=
  univ.filter fun z : List.Vector V (j+2) =>
    z.toList.head? = some uv.1 ∧ z.toList.getLast? = some uv.2 ∧
    z.toList.IsChain (Adj h.toFinset) ∧ localAt b h z.toList

omit [Fintype V] in
theorem priorEdges {e : Sym2 B} {uv : V × V} {p : Word B}
    (m : p ∈ earlier D τ j e uv) :
    p.length = j+1 ∧ endsAt D.G D.π p uv ∧
    ∀ a ∈ p, a ∈ D.G ∧ D.rank a < D.rank e := by
  obtain ⟨old,lt⟩ := mem_filter.mp m
  obtain ⟨u,_,hu⟩ := mem_biUnion.mp old
  obtain ⟨_,⟨⟨_,_,alt⟩,_⟩,ep,_⟩ := mem_filter.mp hu
  obtain ⟨len,_,_,inc,_⟩ := alternating_info alt
  exact ⟨len,ep,fun a ha => ⟨inc a ha,lt_of_le_of_lt
    (Finset.le_sup (f := D.rank) (List.mem_toFinset.mpr ha)) lt⟩⟩

theorem prior_le (e : Sym2 B) (uv : V × V) {g h : List (Sym2 V)}
    (pre : h <+: g) (loc : Local D b g) (simple : ∀ x, s(x,x) ∉ S)
    (past : ∀ a ∈ D.G, D.rank a < D.rank e → projectEdge D.π a ∈ h) :
    (earlier D τ j e uv).card ≤ (localWords h b j uv).card := by
  let key := fun p : Word B => p.map (projectEdge D.π)
  let word := fun z : List.Vector V (j+2) => chainEdges z.toList
  have sub : (earlier D τ j e uv).image key ⊆ (localWords h b j uv).image word := by
    intro w hw
    obtain ⟨p,m,rfl⟩ := mem_image.mp hw
    obtain ⟨len,⟨x,y,T,rfl⟩,old⟩ := priorEdges D τ m
    obtain ⟨l,n,last,eq⟩ := follow D T
    have inc : ∀ a ∈ p, projectEdge D.π a ∈ h :=
      fun a ha => past a (old a ha).1 (old a ha).2
    let z : List.Vector V (j+2) := ⟨D.π x :: l,by simp [n,len]⟩
    refine mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,rfl,last,?_,locality D pre loc T inc eq⟩,eq⟩
    apply chain
    · change ∀ a ∈ chainEdges (D.π x :: l), a ∈ h
      rw [eq]
      intro a ha
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
      exact inc _ hv
    change ∀ v, s(v,v) ∉ chainEdges (D.π x :: l)
    rw [eq]
    intro v hv
    obtain ⟨a,ha,t⟩ := List.mem_map.mp hv
    exact simple v (t ▸ D.inc a (old a ha).1)
  have inj : Set.InjOn key ↑(earlier D τ j e uv) := by
    intro p hp q hq
    exact map_inj_on D.unique (fun a ha => ((priorEdges D τ hp).2.2 a ha).1)
      (fun a ha => ((priorEdges D τ hq).2.2 a ha).1)
  exact (card_image_of_injOn inj).symm.le.trans ((card_le_card sub).trans card_image_le)

def psi (j : ℕ) (e : Sym2 B) :=
  univ.filter fun uv => (fresh D τ j e uv).Nonempty

theorem dispersion {e : Sym2 B} (he : e ∈ D.G) {A : ℕ} {g h : List (Sym2 V)}
    (pre : h <+: g) (loc : Local D b g) (simple : ∀ x, s(x,x) ∉ S)
    (past : ∀ a ∈ D.G, D.rank a < D.rank e → projectEdge D.π a ∈ h)
    (mass : (∑ uv ∈ psi D τ j e, (localWords h b j uv).card) ≤ A*d^j)
    (pos : 0 < τ) (lim : 2*((j+1)*2) ≤ τ) (big : 8*k*((j+1)*2)*A ≤ τ) :
    4*k*(∑ uv ∈ psi D τ j e, (rejected D τ j e uv).card) ≤ d^j := by
  by_cases zero : j = 0
  · simp [zero,singleton]
  apply lemma_3_6 _ (fun uv => (earlier D τ j e uv).card) (fun uv => (fresh D τ j e uv).card)
    _ (j := j+1) (d := d) (by omega) pos _ _ _ _ lim big
  · exact (sum_le_sum (fun uv _ => prior_le D τ e uv pre loc simple past)).trans mass
  · exact fun uv _ => tied D τ he uv (by omega)
  · exact fun _ _ => card_le_card sdiff_subset
  exact fun uv _ => overflow D τ e uv
end
end VFTEmulators.Chrono
