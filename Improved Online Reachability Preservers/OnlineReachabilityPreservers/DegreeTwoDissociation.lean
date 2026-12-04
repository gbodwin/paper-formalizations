import OnlineReachabilityPreservers.DegreeTwoBlockOrder
import OnlineReachabilityPreservers.HalfFivePartnerForestRepair
import Mathlib.Combinatorics.SimpleGraph.Paths

/-! Degree-one selections in paths and cycles of a degree-two graph. -/

namespace OnlineReachabilityPreservers

open Finset SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private noncomputable def degreeTwoComponentVerts (c : G.ConnectedComponent) : Finset V := by
  classical
  exact univ.filter (fun x => x ∈ c.supp)

omit [DecidableRel G.Adj] in
private theorem mem_degreeTwoComponentVerts {c : G.ConnectedComponent} {x : V} :
    x ∈ degreeTwoComponentVerts G c ↔ x ∈ c.supp := by
  classical
  simp [degreeTwoComponentVerts]

private theorem three_fifths_floor (n : ℕ) (lower : 3 ≤ n) (four : n ≠ 4) (seven : n ≠ 7) :
    3*n ≤ 5*(2*n/3) := by
  by_cases enough : 8 ≤ n
  · omega
  · interval_cases n <;> omega

/-- A selector along a component path. On a cycle it also omits the
last vertex, so the closing edge cannot join two selected vertices. -/
private theorem degreeTwo_component_dissociation
    (degree : ∀ v, G.degree v ≤ 2)
    (cycles : ∀ {v} (walk : G.Walk v v), walk.IsCycle → walk.length ≠ 4 ∧ walk.length ≠ 7)
    (c : G.ConnectedComponent) :
    ∃ kept : Finset V, (∀ x ∈ kept, x ∈ c.supp) ∧ HasAtMostOneNeighbor G.Adj kept ∧
      3*(degreeTwoComponentVerts G c).card ≤ 5*kept.card := by
  classical
  obtain ⟨u,v,path,simple,span,edges⟩ := degreeTwo_component_path G degree c
  let n := path.length+1
  let closed := 2 ≤ path.length ∧ G.Adj v u
  let r := if closed then 2*n/3 else (2*n+2)/3
  let lane (a : Fin r) := 3*(a.val/2)+a.val%2
  have inside (a : Fin r) : lane a < n := by
    have h := a.isLt
    dsimp [r] at h
    dsimp [lane]
    split at h <;> omega
  have excludesWrap (a : Fin r) (h : closed) : lane a+1 < n := by
    have thin : a.val < 2*n/3 := by simpa [r,h] using a.isLt
    dsimp [lane]
    omega
  have laneInj : Function.Injective lane := by
    intro a b same
    apply Fin.ext
    dsimp [lane] at same
    omega
  let row (a : Fin n) := path.getVert a.val
  have rowInj : Function.Injective row := by
    intro a b same
    apply Fin.ext
    exact simple.getVert_injOn (show a.val ≤ path.length from Nat.le_of_lt_succ a.isLt)
      (show b.val ≤ path.length from Nat.le_of_lt_succ b.isLt) same
  let chosen (a : Fin r) := path.getVert (lane a)
  have chosenInj : Function.Injective chosen := by
    intro a b same
    apply laneInj
    exact congrArg Fin.val (rowInj (a₁ := ⟨lane a,inside a⟩) (a₂ := ⟨lane b,inside b⟩) same)
  let kept := (univ : Finset (Fin r)).image chosen
  have support : (univ : Finset (Fin n)).image row = (degreeTwoComponentVerts G c) := by
    ext x
    rw [mem_degreeTwoComponentVerts,← span]
    constructor
    · rintro hit
      obtain ⟨a,_,rfl⟩ := mem_image.mp hit
      have bound := a.isLt
      exact SimpleGraph.Walk.mem_support_iff_exists_getVert.mpr ⟨a.val,rfl,by dsimp [n] at bound; omega⟩
    · intro hit
      obtain ⟨a,rfl,within⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hit
      exact mem_image.mpr ⟨⟨a,by dsimp [n]; omega⟩,mem_univ _,rfl⟩
  have supportCard : (degreeTwoComponentVerts G c).card = n := by
    rw [← support,card_image_of_injective _ rowInj,card_univ,Fintype.card_fin]
  have keptCard : kept.card = r := by
    rw [card_image_of_injective _ chosenInj,card_univ,Fintype.card_fin]
  have insideComponent {x : V} (member : x ∈ kept) : x ∈ c.supp := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp member
    have within := inside a
    exact (span _).mp (SimpleGraph.Walk.mem_support_iff_exists_getVert.mpr
      ⟨lane a,rfl,by dsimp [n] at within; omega⟩)
  have neighboring {a b : Fin r} (adj : G.Adj (chosen a) (chosen b)) :
      lane a+1=lane b ∨ lane b+1=lane a := by
    have ina := inside a
    have inb := inside b
    have ways := edges (lane a) (lane b) (by dsimp [n] at ina; omega) (by dsimp [n] at inb; omega) adj
    by_cases isClosed : closed
    · have openA := excludesWrap a isClosed
      have openB := excludesWrap b isClosed
      dsimp [n] at openA openB
      omega
    · rcases ways with near | near | ⟨begin,last⟩ | ⟨last,begin⟩
      · exact Or.inl near
      · exact Or.inr near
      · have endEdge : G.Adj v u := by
          have road : G.Adj (path.getVert (lane a)) (path.getVert (lane b)) := adj
          simpa [begin,last] using road.symm
        have short : path.length < 2 := by
          by_contra! enough
          exact isClosed ⟨enough,endEdge⟩
        have distinct : lane a ≠ lane b := fun same => adj.ne (congrArg path.getVert same)
        omega
      · have endEdge : G.Adj v u := by
          have road : G.Adj (path.getVert (lane a)) (path.getVert (lane b)) := adj
          simpa [begin,last] using road
        have short : path.length < 2 := by
          by_contra! enough
          exact isClosed ⟨enough,endEdge⟩
        have distinct : lane a ≠ lane b := fun same => adj.ne (congrArg path.getVert same)
        omega
  refine ⟨kept,fun _ h => insideComponent h,?_,?_⟩
  · intro x y z hx hy hz xy xz
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    obtain ⟨d,_,rfl⟩ := mem_image.mp hz
    have nearB := neighboring (xy.elim id SimpleGraph.Adj.symm)
    have nearD := neighboring (xz.elim id SimpleGraph.Adj.symm)
    suffices same : lane b = lane d by rw [show chosen b = chosen d from congrArg path.getVert same]
    have avoids (t : Fin r) : lane t % 3 ≠ 2 := by
      dsimp [lane]
      omega
    have ra := avoids a
    have rb := avoids b
    have rd := avoids d
    rcases nearB with hb | hb <;> rcases nearD with hd | hd <;> omega
  · rw [supportCard,keptCard]
    by_cases h : closed
    · have long := h.1
      have close := h.2
      have cycle : (path.cons close).IsCycle :=
        (SimpleGraph.Walk.cons_isCycle_iff path close).mpr
          ⟨simple, fun on => by
            have one := simple.length_eq_one_of_mem_edges (Sym2.eq_swap ▸ on)
            omega⟩
      have lengths := cycles _ cycle
      have exactLength : (path.cons close).length = n := by simp [n, Nat.add_comm]
      have notFour : n ≠ 4 := exactLength ▸ lengths.1
      have notSeven : n ≠ 7 := exactLength ▸ lengths.2
      have atLeast : 3 ≤ n := by dsimp [n]; omega
      rw [show r = 2*n/3 from ite_eq_left h]
      exact three_fifths_floor n atLeast notFour notSeven
    · rw [show r = (2*n+2)/3 from ite_eq_right h]
      omega

/-- In a graph of maximum degree two, paths and cycles other than lengths
four and seven each admit a degree-one subset retaining three fifths. -/
theorem degreeTwo_exists_large_induced_degree_one
    (degree : ∀ v, G.degree v ≤ 2)
    (cycles : ∀ {v} (walk : G.Walk v v), walk.IsCycle → walk.length ≠ 4 ∧ walk.length ≠ 7) :
    ∃ kept : Finset V, HasAtMostOneNeighbor G.Adj kept ∧ 3*Fintype.card V ≤ 5*kept.card := by
  classical
  let C := G.ConnectedComponent
  let : Fintype C := Fintype.ofFinite C
  choose part inside safe count using degreeTwo_component_dissociation G degree cycles
  let covers : Finset C := univ
  let kept := covers.biUnion part
  have split {c d : C} {x : V} (hx : x ∈ part c) (hy : x ∈ part d) : c = d :=
    ((c.mem_supp_iff x).mp (inside c x hx)).symm.trans ((d.mem_supp_iff x).mp (inside d x hy))
  refine ⟨kept,?_,?_⟩
  · intro x y z hx hy hz xy xz
    obtain ⟨c,_,hx⟩ := mem_biUnion.mp hx
    obtain ⟨d,_,hy⟩ := mem_biUnion.mp hy
    obtain ⟨e,_,hz⟩ := mem_biUnion.mp hz
    have cy := c.mem_supp_of_adj_mem_supp (inside c x hx) (xy.elim id SimpleGraph.Adj.symm)
    have dy : c = d :=
      ((c.mem_supp_iff y).mp cy).symm.trans ((d.mem_supp_iff y).mp (inside d y hy))
    have cz := c.mem_supp_of_adj_mem_supp (inside c x hx) (xz.elim id SimpleGraph.Adj.symm)
    have ez : c = e :=
      ((c.mem_supp_iff z).mp cz).symm.trans ((e.mem_supp_iff z).mp (inside e z hz))
    exact safe c hx (dy.symm ▸ hy) (ez.symm ▸ hz) xy xz
  · have union : covers.biUnion (fun c => (degreeTwoComponentVerts G c)) = (univ : Finset V) := by
      ext x
      simp only [covers,mem_biUnion,mem_degreeTwoComponentVerts,mem_univ,true_and,iff_true]
      exact ⟨G.connectedComponentMk x,by simp⟩
    have coverCard : Fintype.card V = ∑ c ∈ covers, (degreeTwoComponentVerts G c).card := by
      rw [← card_univ,← union,card_biUnion]
      intro a _ b _ distinct
      exact disjoint_left.mpr fun x hx hy => distinct
        (((a.mem_supp_iff x).mp ((mem_degreeTwoComponentVerts G).mp hx)).symm.trans
          ((b.mem_supp_iff x).mp ((mem_degreeTwoComponentVerts G).mp hy)))
    have keptCard : kept.card = ∑ c ∈ covers, (part c).card :=
      card_biUnion (fun _ _ _ _ gap => disjoint_left.mpr fun _ h g => gap (split h g))
    rw [coverCard,keptCard]
    simp only [mul_sum]
    exact sum_le_sum (fun c _ => count c)

/-- The same selection on a prescribed subset of the vertices. -/
theorem degreeTwo_exists_large_induced_degree_one_of_subset
    (degree : ∀ v, G.degree v ≤ 2)
    (cycles : ∀ {v} (walk : G.Walk v v), walk.IsCycle → walk.length ≠ 4 ∧ walk.length ≠ 7)
    (s : Finset V) :
    ∃ kept ⊆ s, HasAtMostOneNeighbor G.Adj kept ∧ 3*s.card ≤ 5*kept.card := by
  classical
  let H := G.induce (↑s : Set V)
  let embed : H ↪g G := SimpleGraph.Embedding.induce (↑s : Set V)
  have subdegree (x : ↥s) : H.degree x ≤ 2 := by
    refine le_trans ?_ (degree x.val)
    rw [← H.card_neighborFinset_eq_degree,← G.card_neighborFinset_eq_degree]
    exact card_le_card_of_injOn Subtype.val
      (fun y on => (G.mem_neighborFinset _ _).mpr ((H.mem_neighborFinset _ _).mp on))
      (fun _ _ _ _ eq => Subtype.ext eq)
  have subcycles {x : ↥s} (walk : H.Walk x x) (cycle : walk.IsCycle) :
      walk.length ≠ 4 ∧ walk.length ≠ 7 := by
    have mapped := (SimpleGraph.Walk.isCycle_map_iff_of_injective
      (f := embed.toHom) embed.injective).mpr cycle
    simpa only [SimpleGraph.Walk.length_map] using cycles _ mapped
  obtain ⟨part,safe,count⟩ := degreeTwo_exists_large_induced_degree_one H subdegree
    (fun {_} walk on => subcycles walk on)
  let kept := part.image Subtype.val
  have sub : kept ⊆ s := by
    intro x on
    obtain ⟨label,_,rfl⟩ := mem_image.mp on
    exact label.property
  refine ⟨kept,sub,?_,?_⟩
  · intro x y z hx hy hz left right
    obtain ⟨a,onA,rfl⟩ := mem_image.mp hx
    obtain ⟨b,onB,rfl⟩ := mem_image.mp hy
    obtain ⟨c,onC,rfl⟩ := mem_image.mp hz
    exact congrArg Subtype.val (safe onA onB onC left right)
  · rw [card_image_of_injective _ Subtype.val_injective]
    have cardSub : Fintype.card ↥(↑s : Set V) = s.card := by
      rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,Set.ncard_coe_finset]
    simpa only [cardSub] using count

end OnlineReachabilityPreservers
