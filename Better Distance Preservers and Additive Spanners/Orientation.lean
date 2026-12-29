import Branch
namespace Better.Branch
open Finset
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

theorem on_neighbors (π : Scheme G) (P : Arcs V)
    (adj : ∀ p ∈ P, G.Adj p.1 p.2) : directed π P = P := by
  have only (p : V × V) (hp : p ∈ P) (e : V × V) : uses π p e ↔ p = e := by
    let w := π p
    have a := adj p hp
    have one : w.n ≤ 1 := w.sh (Walk.one (mem_arcs.mpr a))
    have last : w.w.atV w.n = p.2 := w.w.last
    have n : w.n = 1 := by
      by_contra bad
      exact a.ne (w.w.first.symm.trans ((congrArg w.w.atV (show 0 = w.n by omega)).trans last))
    have end1 : w.w.atV 1 = p.2 := (congrArg w.w.atV n.symm).trans last
    have eq : (w.w.atV 0,w.w.atV 1) = p := Prod.ext w.w.first end1
    constructor
    · rintro ⟨i,hi,rfl⟩
      change i < w.n at hi
      rw [show i=0 by omega]
      exact eq.symm
    rintro rfl
    exact ⟨0,show 0 < w.n by omega,eq⟩
  ext e
  rw [mem]
  constructor
  · rintro ⟨p,hp,u⟩
    exact (only p hp e).mp u ▸ hp
  intro h
  exact ⟨e,h,(only e h e).mpr rfl⟩

/-- The star example even in the presence of extra edges between leaves. -/
theorem orientation [DecidableEq V] (π : Scheme G) (r : V) (S : Finset V)
    (adj : ∀ v ∈ S, G.Adj r v) :
    (events π (S.image (fun v => (r,v)))).card = 0 ∧
    (events π (S.image (fun v => (v,r)))).card = S.card*S.card-S.card := by
  let A := S.image (fun v => (r,v))
  let B := S.image (fun v => (v,r))
  have ha : directed π A = A := by
    apply on_neighbors
    intro p hp
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
    exact adj v hv
  have hb : directed π B = B := by
    apply on_neighbors
    intro p hp
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
    exact (adj v hv).symm
  have head (p : V × V) (hp : p ∈ B) : p.2 = r := by
    obtain ⟨v,_,rfl⟩ := mem_image.mp hp
    rfl
  change (events π A).card = 0 ∧ (events π B).card = _
  constructor
  · rw [count,ha,card_eq_zero,filter_eq_empty_iff]
    rintro ⟨p,q⟩ h ⟨eq,ne⟩
    obtain ⟨hp,hq⟩ := mem_product.mp h
    obtain ⟨v,_,e⟩ := mem_image.mp hp
    obtain ⟨u,_,f⟩ := mem_image.mp hq
    have a : p.1 = r := (congrArg Prod.fst e).symm
    have b : q.1 = r := (congrArg Prod.fst f).symm
    exact ne (Prod.ext (a.trans b.symm) eq)
  have all : events π B = B.offDiag := by
    rw [count,hb]
    ext z
    rw [mem_filter,mem_product,mem_offDiag]
    exact ⟨fun h => ⟨h.1.1,h.1.2,h.2.2⟩,fun h =>
      ⟨⟨h.1,h.2.1⟩,(head _ h.1).trans (head _ h.2.1).symm,h.2.2⟩⟩
  rw [all,offDiag_card,show B.card = S.card from
    card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
end Better.Branch
