import OptimalInner.Spanner

namespace OptimalInner
noncomputable section
variable {V : Type} [DecidableEq V]

def Graph.edges (G : Graph V) : Finset (Finset V) := by
  classical
  exact ((G.nodes ×ˢ G.nodes).filter (fun e => G.adj e.1 e.2)).image
    (fun e => ({e.1,e.2} : Finset V))

theorem Graph.pair (G : Graph V) {x y : V} :
    ({x,y} : Finset V) ∈ G.edges ↔ G.adj x y := by
  classical
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,mem,eq⟩ := Finset.mem_image.mp h
    have he : G.adj a b := (Finset.mem_filter.mp mem).2
    have eq' := congrArg (fun s : Finset V => (s : Set V)) eq
    simp only [Finset.coe_insert,Finset.coe_singleton] at eq'
    rcases Set.pair_eq_pair_iff.mp eq' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact he
    · exact G.symm _ _ he
  · intro h
    exact Finset.mem_image.mpr ⟨(x,y),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr (G.endpoints _ _ h),h⟩,rfl⟩

namespace Obstacle
open Outer Stripe Product Pipe

variable {m ν f d ψ k : ℕ} {a r c h : ℤ} (A : Assignment m ν c h)
variable {p : Label}

theorem core_present (g : Good m ν f d ψ a r c h)
    (hd : p ∈ family a r (labels c h)) (le : k+1 ≤ steps a r p)
    (i : Fin k) (j : Fin f) : privateEdge A p i j ∈ (graph A g).edges := by
  classical
  have w := inner_walk A g hd (i := i.val+1) (by omega) (by omega)
  have w' : Travel (Allowed A a r f d (graph A g).edges) (enter A d p (i.val+1))
      (leave A d p (i.val+1)) (Attach.length m ν f d) := by
    refine Travel.map (R := Pruned A a r f d) id ?_ w
    intro u v e
    exact ⟨e,((graph A g).pair).mpr (Or.inr ⟨u,v,rfl,rfl,e⟩)⟩
  by_contra fail
  have lost : i ∈ broken (graph A g).edges (privateEdge (f := f) A) p :=
    by simp only [broken,Finset.mem_filter]; exact ⟨Finset.mem_univ _,j,fail⟩
  have := price_missing A g hd w' lost
  omega

theorem count_below (g : Good m ν f d ψ a r c h) (fit : 4*r*((k:ℤ)+1) ≤ a) :
    (family a r (labels c h)).card*k*f ≤ (graph A g).edges.card := by
  let F := family a r (labels c h)
  let S := F ×ˢ ((Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin f)))
  let sendEdge := fun z : Label × Fin k × Fin f => privateEdge A z.1 z.2.1 z.2.2
  have inj : Set.InjOn sendEdge (S : Set _) := by
    rintro ⟨p,i,j⟩ hp ⟨q,u,v⟩ hq eq
    obtain ⟨e₁,e₂,e₃⟩ := private_product A g p (Finset.mem_product.mp hp).1
      q (Finset.mem_product.mp hq).1 i j u v eq
    exact Prod.ext e₁ (Prod.ext e₂ e₃)
  have sub : S.image sendEdge ⊆ (graph A g).edges := by
    intro z hz
    obtain ⟨⟨p,i,j⟩,mem,rfl⟩ := Finset.mem_image.mp hz
    have hd : p ∈ F := (Finset.mem_product.mp mem).1
    have bound := le_of_mul_le_mul_left (fit.trans (family_iff.mp hd).2)
      (show 0 < 4*r by have := g.rp; omega)
    exact core_present A g hd (by omega) i j
  have bound := Finset.card_le_card sub
  rw [Finset.card_image_iff.mpr inj] at bound
  simpa only [S,F,Finset.card_product,Finset.card_univ,Fintype.card_fin,Nat.mul_assoc] using bound

theorem count_above (g : Good m ν f d ψ a r c h) :
    (graph A g).edges.card ≤
      (undirected a r (labels c h)).card*ψ + (vertices a r).card*(Attach.pairs m ν f d).card := by
  classical
  let B := pipes A a r d g.pipe
  let P := B.active ×ˢ Finset.range ψ
  let Q := vertices a r ×ˢ Attach.pairs m ν f d
  let pc := fun z : Arc × ℕ =>
    ({B.atIndex z.1 z.2,B.atIndex z.1 (z.2+1)} : Finset (Point (Base m ν)))
  let qc := fun z : Vertex × Finset (Attach.Site m ν) => z.2.image (place z.1)
  have sub : (graph A g).edges ⊆ P.image pc ∪ Q.image qc := by
    intro z hz
    obtain ⟨⟨x,y⟩,mem,rfl⟩ := Finset.mem_image.mp hz
    have edge : B.Edge (Pruned A a r f d) x y := (Finset.mem_filter.mp mem).2
    apply Finset.mem_union.mpr
    rcases edge with ⟨e,he,i,hi,eq⟩|⟨u,v,rfl,rfl,pr⟩
    · left
      refine Finset.mem_image.mpr ⟨(e,i),Finset.mem_product.mpr ⟨he,Finset.mem_range.mpr hi⟩,?_⟩
      rcases eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rfl
      · exact Finset.pair_comm _ _
    · right
      obtain ⟨eq,hu,ev⟩ := pruned_info A g.rp g.large g.dirs pr
      refine Finset.mem_image.mpr ⟨(u.1,{u.2,v.2}),Finset.mem_product.mpr
        ⟨hu,(Attach.pair_iff g.inner).mpr ev⟩,?_⟩
      simp only [qc,Finset.image_insert,Finset.image_singleton,place]
      rw [show (u.1,v.2) = v by rw [eq]]
  have bound := (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
  rw [count_undirected g.rp g.large g.dirs]
  unfold P Q at bound
  rw [Finset.card_product,Finset.card_range,Finset.card_product] at bound
  exact bound

end Obstacle
end
end OptimalInner

/-! Theorem 6.9. Counts for the parameter powers in the proof on page 20.
The two distinct powers in the theorem display are recorded separately. -/
namespace OptimalInner.Obstacle
open Outer Stripe Product Pipe

variable {m ν f d ψ k : ℕ} {a r c h : ℤ} (A : Assignment m ν c h)

theorem volume_lower (g : Good m ν f d ψ a r c h) (lg : d*m^3 ≤ ν) :
    320000*a^3*r*m*(ν:ℤ)^4 ≤ ((graph A g).nodes.card:ℤ) := by
  have hr : 4 ≤ r := g.rad.symm ▸ radius_pos g.cp g.hp
  have low := (Attach.cardinalities g.inner lg).1.1
  have eq : (m:ℤ)^3*f^2 = m*(ν:ℤ)^4 := by
    calc
      _ = m*((m:ℤ)*f)^2 := by ring
      _ = _ := by rw [Attach.square g.inner]; ring
  have h₁ := mul_le_mul_of_nonneg_left low (Int.natCast_nonneg (vertices a r).card)
  have h₂ := congrArg (fun z : ℤ => 2*a^3*r*z) eq
  rw [vertices_exact hr g.large] at h₁
  rw [order_exact,Nat.cast_add,Nat.cast_mul,vertices_exact hr g.large]
  linarith only [h₁,h₂,Int.natCast_nonneg ((undirected a r (labels c h)).card*(ψ-1))]

theorem size_bounds (g : Good m ν f d ψ a r c h)
    (ec : c = 4*(m:ℤ)^3) (eh : h+1 = ν) (lg : d*m^3 ≤ ν)
    (ep : (m:ℤ)^2*ψ = (ν:ℤ)^3)
    (hk : a ≤ 8*r*k) (fit : 4*r*((k:ℤ)+1) ≤ a) :
    a^3*r*(m:ℤ)^2*(ν:ℤ)^4 ≤ 2048*((graph A g).edges.card:ℤ) ∧
    ((graph A g).edges.card:ℤ) ≤ 1922056*a^3*r*(m:ℤ)^2*(ν:ℤ)^4 := by
  have hm : 0 < (m:ℤ) := by exact_mod_cast g.inner.mpos
  have hn : 0 < (ν:ℤ) := by exact_mod_cast Attach.nu_pos g.inner
  have hr : 4 ≤ r := g.rad.symm ▸ radius_pos g.cp g.hp
  constructor
  · have low := core_lower hm hn ec eh g.hp g.rad g.large (Attach.square g.inner) hk
    have e : ((family a r (labels c h)).card:ℤ)*k*f ≤ ((graph A g).edges.card:ℤ) := by
      exact_mod_cast count_below A g fit
    linarith only [low,e]
  have up := count_above A g
  have estimate : ((graph A g).edges.card:ℤ) ≤
      (undirected a r (labels c h)).card*(ψ:ℤ) +
      (vertices a r).card*((Attach.pairs m ν f d).card:ℤ) := by exact_mod_cast up
  have inner := mul_le_mul_of_nonneg_left (Attach.cardinalities g.inner lg).2.2
    (Int.natCast_nonneg (vertices a r).card)
  rw [vertices_exact hr g.large] at estimate inner
  have pipes' := mul_le_mul_of_nonneg_right (edge_bounds g.cp g.hp g.rad g.large).2
    (Int.natCast_nonneg ψ)
  have ei : (m:ℤ)^4*f^2 = (m:ℤ)^2*(ν:ℤ)^4 := by
    calc
      _ = (m:ℤ)^2*((m:ℤ)*f)^2 := by ring
      _ = _ := by rw [Attach.square g.inner]; ring
  have outer : c*(h+1)*ψ = 4*m*(ν:ℤ)^4 := by
    rw [eh,ec]
    calc
      _ = 4*m*ν*((m:ℤ)^2*ψ) := by ring
      _ = _ := by rw [ep]; ring
  have ap : 0 ≤ a := by have := g.large; omega
  have extra := mul_le_mul_of_nonneg_left (show (m:ℤ) ≤ (m:ℤ)^2 by nlinarith)
    (mul_nonneg (mul_nonneg (pow_nonneg ap 3) g.rp.le) (pow_nonneg hn.le 4))
  have ei' := congrArg (fun z : ℤ => a^3*r*z) ei
  have eo' := congrArg (fun z : ℤ => a^3*r*z) outer
  linarith only [estimate,inner,pipes',ei',eo',extra]

theorem density (g : Good m ν f d ψ a r c h)
    (ec : c = 4*(m:ℤ)^3) (eh : h+1 = ν) (lg : d*m^3 ≤ ν)
    (ep : (m:ℤ)^2*ψ = (ν:ℤ)^3)
    (hk : a ≤ 8*r*k) (fit : 4*r*((k:ℤ)+1) ≤ a) :
    m*(graph A g).nodes.card ≤ 659570688*(graph A g).edges.card ∧
      (graph A g).edges.card ≤ 7*m*(graph A g).nodes.card := by
  have up := mul_le_mul_of_nonneg_left (order_upper A g ec eh lg ep) (Int.natCast_nonneg m)
  have low := mul_le_mul_of_nonneg_left (volume_lower A g lg) (Int.natCast_nonneg m)
  obtain ⟨el,eu⟩ := size_bounds A g ec eh lg ep hk fit
  constructor
  · have val : (m:ℤ)*(graph A g).nodes.card ≤ 659570688*((graph A g).edges.card:ℤ) := by
      linarith only [el,up]
    exact_mod_cast val
  · have val : ((graph A g).edges.card:ℤ) ≤ 7*(m:ℤ)*(graph A g).nodes.card := by
      linarith only [eu,low,Int.natCast_nonneg (graph A g).edges.card]
    exact_mod_cast val

end OptimalInner.Obstacle
