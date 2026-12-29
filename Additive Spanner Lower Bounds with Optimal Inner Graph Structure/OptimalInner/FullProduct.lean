import OptimalInner.Moves

namespace OptimalInner

/-- The multiplicative clause of Definition 1.1 on the finite graph model. -/
def Multiplicative {V : Type} (G H : Graph V) (k : ℝ) :=
  H.nodes = G.nodes ∧ (∀ u v, H.adj u v → G.adj u v) ∧
    ∀ x ∈ G.nodes, ∀ y ∈ G.nodes, ∀ n, Dist G x y n →
      ∃ l, Dist H x y l ∧ (l:ℝ) ≤ (n:ℝ)*k

namespace Obstacle
open Outer Stripe Product Pipe
open scoped Classical
variable {m ν f d ψ k : ℕ} {a r c h : ℤ} (A : Assignment m ν c h)
variable (g : Good m ν f d ψ a r c h) {p : Label}

theorem leg_unique (hp : p ∈ family a r (labels c h)) (i : ℕ)
    {π : ℕ → Attach.Site m ν} (w : OnVisit A f d p i π)
    (t : ℕ) (ht : t ≤ Attach.length m ν f d) : π t = leg A g p i t := by
  obtain ⟨u,v⟩ := aligned A hp d i
  obtain ⟨-,front,middle,back⟩ := Attach.claim_A_9 g.inner w.1
    (w.2.1.trans u) (w.2.2.trans v) le_rfl
  obtain ⟨walk,start,stop⟩ := leg_spec A g p i
  obtain ⟨-,front',middle',back'⟩ := Attach.claim_A_9 g.inner walk start stop le_rfl
  let D := Attach.D m ν d
  by_cases first : t ≤ D
  · exact (front t first).trans (front' t first).symm
  by_cases second : t ≤ D+f
  · have le : t-D ≤ f := by omega
    have e := (middle _ le).trans (middle' _ le).symm
    rw [Nat.add_sub_of_le (show D ≤ t by omega)] at e
    exact e
  have le : Attach.length m ν f d-t ≤ D := by
    change D+f+D-t ≤ D
    omega
  have e := (back _ le).trans (back' _ le).symm
  rw [Nat.sub_sub_self ht] at e
  exact e

theorem full_cover :
    (graph A g).edges = (family a r (labels c h)).biUnion (fullEdges A g) := by
  apply Finset.Subset.antisymm
  · intro e he
    obtain ⟨⟨x,y⟩,mem,rfl⟩ := Finset.mem_image.mp he
    have edge : (pipes A a r d g.pipe).Edge (Pruned A a r f d) x y :=
      (Finset.mem_filter.mp mem).2
    rcases edge with ⟨arc',active,t,lt,eq⟩ | ⟨u,v,rfl,rfl,pr⟩
    · obtain ⟨p,hp,i,hi,rfl⟩ := arc_iff.mp active
      change t < ψ at lt
      have bound := Nat.mul_le_mul_left (span m ν f d ψ) hi
      rw [Nat.mul_succ] at bound
      refine Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_image.mpr
        ⟨span m ν f d ψ*i+Attach.length m ν f d+t,Finset.mem_Ico.mpr ⟨by omega,?_⟩,?_⟩⟩
      · have z : span m ν f d ψ = Attach.length m ν f d+ψ := rfl
        omega
      · rw [edgeTime,Nat.add_assoc _ t 1,lift_pipe A g hp i lt.le,lift_pipe A g hp i lt]
        rcases eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · rfl
        · exact Finset.pair_comm _ _
    · obtain ⟨p,hp,i,ip,hi,π,w,t,lt,ex,ey,pair⟩ := pr
      have left := Nat.le_mul_of_pos_right (span m ν f d ψ) ip
      have bound := Nat.mul_le_mul_left (span m ν f d ψ) hi
      rw [Nat.mul_succ] at bound
      have z : span m ν f d ψ = Attach.length m ν f d+ψ := rfl
      refine Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_image.mpr
        ⟨span m ν f d ψ*i+t,Finset.mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩⟩
      rw [edgeTime,Nat.add_assoc,lift_leg A g p i lt.le,lift_leg A g p i lt,
        ← leg_unique A g hp i w t lt.le,← leg_unique A g hp i w (t+1) lt]
      rcases pair with ⟨hx,hy⟩ | ⟨hx,hy⟩
      · rw [show u = (atV p i,π t) from Prod.ext ex hx,
          show v = (atV p i,π (t+1)) from Prod.ext ey hy]
        rfl
      · rw [show v = (atV p i,π t) from Prod.ext ey hy,
          show u = (atV p i,π (t+1)) from Prod.ext ex hx]
        exact Finset.pair_comm _ _
  · intro e he
    obtain ⟨p,hp,h⟩ := Finset.mem_biUnion.mp he
    exact full_sub A g hp h

/-- One assignment realizes order, density, path count, exact pruning
and the designated private edge set at every internal visit. -/
theorem theorem_6_9 (ec : c = 4*(m:ℤ)^3) (eh : h+1 = ν) (lg : d*m^3 ≤ ν)
    (ep : (m:ℤ)^2*ψ = (ν:ℤ)^3) (hk : a ≤ 8*r*k) (fit : 4*r*((k:ℤ)+1) ≤ a) :
    ∃ T : Assignment m ν c h,
      (320000*a^3*r*m*(ν:ℤ)^4 ≤ ((graph T g).nodes.card:ℤ) ∧
        ((graph T g).nodes.card:ℤ) ≤ 322056*a^3*r*m*(ν:ℤ)^4) ∧
      (m*(graph T g).nodes.card ≤ 659570688*(graph T g).edges.card ∧
        (graph T g).edges.card ≤ 7*m*(graph T g).nodes.card) ∧
      (a^2*r^4 ≤ 262144*c^5*(((family a r (labels c h)).image (fullEdges T g)).card:ℤ) ∧
        c^5*(((family a r (labels c h)).image (fullEdges T g)).card:ℤ) ≤ a^2*r^4) ∧
      (graph T g).edges = (family a r (labels c h)).biUnion (fullEdges T g) ∧
      ∀ p ∈ family a r (labels c h), Function.Injective (liftAt T g p) ∧
        (∀ t, Attach.length m ν f d ≤ t → t < span m ν f d ψ * steps a r p →
          (graph T g).adj (liftAt T g p t) (liftAt T g p (t+1))) ∧
        ∀ i, 0 < i → i < steps a r p →
          ∃ S : Saved m ν, S.card = f ∧ S ⊆ (graph T g).edges ∧ S ⊆ fullEdges T g p ∧
          (∀ j : Fin f, edgeTime T g p (span m ν f d ψ * i + (Attach.D m ν d+j.val)) ∈ S) ∧
          ∀ q ∈ family a r (labels c h), p ≠ q → Disjoint S (fullEdges T g q) := by
  obtain ⟨T⟩ := assignment_exists g.cp g.hp ec eh
  refine ⟨T,⟨volume_lower T g lg,order_upper T g ec eh lg ep⟩,
    density T g ec eh lg ep hk fit,?_,full_cover T g,?_⟩
  · rw [full_count]
    exact (theorem_6_6 g.cp g.hp g.rad g.large).2.2.2
  · intro p hp
    exact ⟨lift_injective T g hp,fun _ => lift_run T g hp,fun _ => theorem_6_9_2 T g hp⟩

end Obstacle
end OptimalInner
