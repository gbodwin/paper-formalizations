import ForkPaths
import ArcSupport
namespace Better.Fork
open Finset Branch
variable {k : ℕ}

theorem all_minimum (π : Scheme (graph k)) : Minimum π (demands k) := by
  intro ρ
  rw [full π,full ρ]

theorem many (ρ : Scheme (graph k)) :
    k*k-k ≤ (events (route ρ id) (demands k)).card := by
  let B := (univ : Finset (Fin k)).offDiag
  classical
  have sz : B.card = k*k-k := by simp [B,offDiag_card]
  rw [← sz]
  apply card_le_card_of_injOn (fun p => ((a p.1,w),(a p.2,w)))
  · rintro ⟨i,j⟩ h
    apply mem_filter.mpr
    refine ⟨mem_univ _,(event_iff _ _).mpr ⟨⟨(used ρ id i).mpr ⟨i,rfl⟩,
      (used ρ id j).mpr ⟨j,rfl⟩⟩,rfl,?_⟩⟩
    intro eq
    exact (mem_offDiag.mp h).2.2 (by simpa [a] using eq)
  rintro ⟨i,j⟩ _ ⟨l,t⟩ _ eq
  simpa [a] using eq

/-- Each of the k incoming arcs responsible for these events can be
avoided by every demand at once while leaving the undirected overlay intact. -/
theorem optional (ρ : Scheme (graph k)) (hk : 2 ≤ k) (j : Fin k) :
    (a j,w) ∈ directed (route ρ id) (demands k) ∧
    ∃ τ : Scheme (graph k), directed τ (demands k) ⊆ directed (route ρ id) (demands k) ∧
      (a j,w) ∉ directed τ (demands k) ∧ overlay τ (demands k) = (graph k).edgeSet := by
  let u : Fin k := ⟨0,by omega⟩
  let v : Fin k := ⟨1,by omega⟩
  have diff : u ≠ v := by intro eq;have h := congrArg Fin.val eq;exact Nat.zero_ne_one h
  obtain ⟨l,ne⟩ : ∃ l : Fin k, l ≠ j := by
    by_cases h : u = j
    · exact ⟨v,h ▸ diff.symm⟩
    exact ⟨u,h⟩
  let τ := route ρ (fun _ => l)
  refine ⟨(used ρ id j).mpr ⟨j,rfl⟩,τ,?_,
    fun h => ne ((used ρ (fun _ => l) j).mp h).choose_spec,full τ⟩
  intro e he
  obtain ⟨p,hp,r,hr,eq⟩ := (mem τ (demands k)).mp he
  apply (mem _ _).mpr
  by_cases special : ∃ i, p = (x,y i)
  · obtain ⟨i,rfl⟩ := special
    change r < 3 at hr
    change ((via l i).w.atV r,(via l i).w.atV (r+1)) = e at eq
    interval_cases r
    · exact ⟨_,across false true l,0,show 0 < 3 by decide,eq⟩
    · exact ⟨_,across false true l,1,show 1 < 3 by decide,eq⟩
    · exact ⟨_,across false true i,2,show 2 < 3 by decide,eq⟩
  have same : route ρ id p = τ p := by
    obtain ⟨b,c⟩ := p
    rcases b with b|z
    · cases b
      · rcases c with c|⟨c,i⟩
        · rfl
        cases c
        · rfl
        exact (special ⟨i,rfl⟩).elim
      · rfl
    · rfl
  exact ⟨p,hp,by unfold uses;rw [same];exact ⟨r,hr,eq⟩⟩

theorem obstruction (C k : ℕ) (hk : 40*C+2 ≤ k) :
    let G := graph k
    let P := demands k
    let S := sources k
    (∀ u v, G.Reachable u v) ∧ Sources P S ∧ Diameter (arcs G) S 2 ∧
    (∀ ρ : Scheme G, overlay ρ P = G.edgeSet) ∧
    ∃ π : Scheme G, Minimum π P ∧
      C*(P.card*S.card*(2*2+1)) < (events π P).card ∧
      ¬ Irredundant G P (directed π P) := by
  let u : Fin k := ⟨0,by omega⟩
  obtain ⟨ρ,_⟩ := Ties.consistent_scheme (graph k) (connected u) le_rfl
  refine ⟨connected u,fun _ h => (mem_product.mp h).1,diameter u,full,
    route ρ id,all_minimum _,?_,?_⟩
  · apply lt_of_lt_of_le _ (many ρ)
    rw [(sizes k).2.1,(sizes k).2.2]
    have z := Nat.mul_le_mul_right k hk
    nlinarith [Nat.sub_add_cancel (show k ≤ k*k from Nat.le_mul_of_pos_left _ (by omega))]
  intro irr
  obtain ⟨yes,τ,sub,no,_⟩ := optional ρ (by omega) u
  exact no (irr _ sub (support_preserves τ _) yes)
end Better.Fork
