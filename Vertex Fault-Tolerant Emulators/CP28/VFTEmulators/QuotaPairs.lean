import VFTEmulators.CheckpointNineteen
namespace VFTEmulators.Aggregate
open Finset Live VFTEmulators.Inter Chrono
open scoped Classical ENNReal
noncomputable section
variable {V B : Type} [DecidableEq V] [DecidableEq B]
  {k d f b L j τ : ℕ} {S : Graph V} (D : View B S k)
  {G : Graph V} {W : Sym2 V → ℝ≥0∞} {H : Sym2 B → Graph V}
  {P : Sym2 B → Fin k → Finset (Finset V)}
local notation "N" => Fintype.card V

variable [Fintype V] (τ : ℕ)
def fullPairs (j : ℕ) :=
  univ.filter fun uv => τ^((j+1)/2) ≤ (Chrono.pool D τ j uv).card

omit [Fintype V] in
theorem poolInfo {uv : V × V} {p : Word B} (hp : p ∈ Chrono.pool D τ j uv) :
    p.length = j+1 ∧ endsAt D.G D.π p uv ∧ ∀ a ∈ p, a ∈ D.G := by
  obtain ⟨_,_,hu⟩ := mem_biUnion.mp hp
  obtain ⟨_,⟨⟨_,_,alt⟩,_⟩,ep,_⟩ := mem_filter.mp hu
  exact ⟨(alternating_info alt).1,ep,(alternating_info alt).2.2.2.1⟩

omit [Fintype V] in
theorem poolBound {g : List (Sym2 V)} (hb : 0 < b) (loc : Local D b g)
    (eq : g.toFinset = S) (simple : ∀ x, s(x,x) ∉ S) (uv : V × V) :
    (Chrono.pool D τ j uv).card ≤
    (((Length.pool g b j).image (Length.read g)).filter fun l =>
      l.head? = some uv.1 ∧ l.getLast? = some uv.2).card := by
  let key := fun p : Word B => p.map (projectEdge D.π)
  let A := ((Length.pool g b j).image (Length.read g)).filter fun l =>
      l.head? = some uv.1 ∧ l.getLast? = some uv.2
  have sub : (Chrono.pool D τ j uv).image key ⊆ A.image chainEdges := by
    intro w hw
    obtain ⟨p,m,rfl⟩ := mem_image.mp hw
    obtain ⟨len,⟨x,y,T,rfl⟩,old⟩ := poolInfo D τ m
    obtain ⟨l,n,last,eq1⟩ := follow D T
    have inc : ∀ a ∈ p, projectEdge D.π a ∈ g := fun a ha =>
      List.mem_toFinset.mp (eq.symm ▸ D.inc a (old a ha))
    let z : List.Vector V (j+2) := ⟨D.π x :: l,by simp [n,len]⟩
    refine mem_image.mpr ⟨z.toList,mem_filter.mpr ⟨Length.represent hb (List.prefix_refl g)
      z ?_ (locality D (List.prefix_refl g) loc T inc eq1),rfl,last⟩,eq1⟩
    apply chain
    · change ∀ a ∈ chainEdges (D.π x :: l), a ∈ g
      rw [eq1]
      intro a ha
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
      exact inc _ hv
    change ∀ v, s(v,v) ∉ chainEdges (D.π x :: l)
    rw [eq1]
    intro v hv
    obtain ⟨a,ha,t⟩ := List.mem_map.mp hv
    exact simple v (t ▸ D.inc a (old a ha))
  have inj : Set.InjOn key ↑(Chrono.pool D τ j uv) := by
    intro p hp q hq
    exact map_inj_on D.unique (poolInfo D τ hp).2.2 (poolInfo D τ hq).2.2
  exact (card_image_of_injOn inj).symm.le.trans ((card_le_card sub).trans card_image_le)

theorem saturations {g : List (Sym2 V)} (hb : 0 < b) (loc : Local D b g)
    (eq : g.toFinset = S) (simple : ∀ x, s(x,x) ∉ S) (j : ℕ) :
    (fullPairs D τ j).card * τ^((j+1)/2) ≤ 2*S.card*b^j := by
  let A := (Length.pool g b j).image (Length.read g)
  let code := fun l : List V => (l.head?,l.getLast?)
  let tag := fun uv : V × V => (some uv.1,some uv.2)
  have z := sum_card_fiberwise_eq_card_filter A ((fullPairs D τ j).image tag) code
  have inj : Function.Injective tag := by rintro ⟨_,_⟩ ⟨_,_⟩;simp [tag]
  rw [sum_image inj.injOn] at z
  rw [← smul_eq_mul,← sum_const]
  apply le_trans _ (z.le.trans ((card_filter_le ..).trans (card_image_le.trans ?_)))
  · apply sum_le_sum
    intro uv h
    simp only [code,tag,Prod.mk.injEq]
    exact (mem_filter.mp h).2.trans (poolBound D τ hb loc eq simple uv)
  simp only [Length.pool,card_product,card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fun,
    Fintype.card_fin,eq]
  exact le_of_eq (by ring)

end
end VFTEmulators.Aggregate
