import EpicFail.GirthSix

/-! The disjoint union used to test uniformity in the second length of Lemma 6.3.
The none tag carries the whole graph. Each of 128 further tags restricts
the first coordinate on both sides to the same set S. -/
noncomputable section
namespace EpicFail.Pack
open EpicFail.Odd

abbrev Tag := Option (Fin 128)
variable {K : Type} [Fintype K]
def allowed (S : Finset K) : Tag → Finset K
  | none => Finset.univ
  | some _ => S
abbrev Cell (S : Finset K) (i : Tag) := Bool × ↥(allowed S i) × K × K
abbrev V (S : Finset K) := Σ i : Tag, Cell S i
variable {S : Finset K}

def proj (u : V S) : Wenger.Vertex K 0 :=
  .inl (u.2.1,u.2.2.1.val,u.2.2.2)

theorem faithful {u v : V S} (t : u.1 = v.1) (h : proj u = proj v) : u = v := by
  rcases u with ⟨i,b,a,y,z⟩
  rcases v with ⟨j,c,d,e,f⟩
  change i = j at t
  subst j
  simp [proj] at h
  obtain ⟨rfl,h,rfl,rfl⟩ := h
  subst d
  rfl

theorem cells (S : Finset K) (i : Tag) :
    Fintype.card (Cell S i) = 2*(allowed S i).card*(Fintype.card K)^2 := by
  simp [Cell]; ring

theorem order (S : Finset K) :
    Fintype.card (V S) = 2*(Fintype.card K)^2*(Fintype.card K+128*S.card) := by
  rw [Fintype.card_sigma,Fintype.sum_option]
  simp only [cells]
  simp [allowed]
  ring

variable [Field K] [DecidableEq K]

def edgeTest (S : Finset K) : Sym2 (V S) → Prop :=
  Sym2.lift ⟨fun u v => u.1 = v.1 ∧ s(proj u,proj v) ∈ Wenger.graph K 0,
    fun u v => by dsimp; rw [eq_comm (a := u.1),Sym2.eq_swap]⟩

def graph (S : Finset K) : Edges (V S) := by
  classical
  exact Finset.univ.filter (edgeTest S)

theorem induced {u v : V S} : s(u,v) ∈ graph S ↔
    u.1 = v.1 ∧ s(proj u,proj v) ∈ Wenger.graph K 0 := by
  simp only [graph,Finset.mem_filter,Finset.mem_univ,true_and]
  rfl

theorem simple (x : V S) : s(x,x) ∉ graph S :=
  fun h => Wenger.simple _ (induced.mp h).2

def next (u : V S) (x : ↥(allowed S u.1)) : V S :=
  let a : K := u.2.2.1.val
  let y := u.2.2.2.1
  let z := u.2.2.2.2
  if u.2.1 then ⟨u.1,false,x,x.val*a-y,x.val^2*a-z⟩
  else ⟨u.1,true,x,a*x.val-y,a^2*x.val-z⟩

omit [DecidableEq K] in
theorem distinct (u : V S) : Function.Injective (next u) := by
  rcases u with ⟨i,b,a,y,z⟩
  cases b <;> intro x t h <;> simp [next] at h <;> exact h.1

theorem adjacent (u : V S) (x : ↥(allowed S u.1)) : s(u,next u x) ∈ graph S := by
  rw [induced]
  rcases u with ⟨i,b,a,y,z⟩
  cases b
  · exact ⟨rfl,Finset.mem_image.mpr ⟨(a.val,y,z,x.val),Finset.mem_univ _,rfl⟩⟩
  · refine ⟨rfl,Finset.mem_image.mpr ⟨(x.val,x.val*a.val-y,x.val^2*a.val-z,a.val),
      Finset.mem_univ _,?_⟩⟩
    rw [Sym2.eq_swap]
    simp [Wenger.edge,Wenger.left,Wenger.right,proj,next]

theorem exhaustive {u v : V S} (h : s(u,v) ∈ graph S) :
    ∃ x, next u x = v := by
  obtain ⟨t,a⟩ := induced.mp h
  rcases u with ⟨i,b,c,y,z⟩
  rcases v with ⟨j,d,e,f,g⟩
  change i = j at t
  subst j
  refine ⟨e,?_⟩
  cases b
  · obtain ⟨w,hw,rel⟩ := Wenger.stepL (a := (c.val,y,z)) a
    simp [proj,Wenger.right] at hw
    obtain ⟨rfl,rfl⟩ := hw
    simp [Wenger.Rel] at rel
    simp [next,rel.1,rel.2]
  · obtain ⟨w,hw,rel⟩ := Wenger.stepR (b := (c.val,y,z)) a
    simp [proj,Wenger.left] at hw
    obtain ⟨rfl,rfl⟩ := hw
    simp [Wenger.Rel] at rel
    simp [next,rel.1,rel.2]

theorem degree (u : V S) : (nbr (graph S) u).card = (allowed S u.1).card := by
  have eq : nbr (graph S) u = Finset.univ.image (next u) := by
    ext v
    simp only [nbr,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    exact ⟨exhaustive,by rintro ⟨x,rfl⟩; exact adjacent _ _⟩
  rw [eq,Finset.card_image_of_injective _ (distinct u),Finset.card_univ,Fintype.card_coe]

theorem degrees {U : Type} [DecidableEq U] [Fintype U] (H : Edges U) (u : U) :
    (incident H u).card = (nbr H u).card := by
  refine le_antisymm degree_bound ?_
  refine Finset.card_le_card_of_injOn (fun v => s(u,v)) ?_ ?_
  · exact fun _ hv => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).2,by simp⟩
  · intro a _ b _ eq
    rcases Sym2.eq_iff.mp eq with h|h
    · exact h.2
    · exact h.2.trans h.1

theorem handshake {U : Type} [DecidableEq U] [Fintype U] (H : Edges U)
    (no : ∀ u, s(u,u) ∉ H) :
    (∑ u, (incident H u).card) = H.card*2 := by
    unfold incident
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun e he => ?_
    obtain ⟨⟨u,v⟩,rfl⟩ := Three.endpoints e
    have ne : u ≠ v := by rintro rfl; exact no _ he
    have eq : (Finset.univ.filter fun x => x ∈ s(u,v)) = ({u,v} : Finset _) := by ext; simp
    rw [← Finset.card_filter,eq,Finset.card_pair ne]
theorem incident_degree (u : V S) :
    (incident (graph S) u).card = (allowed S u.1).card := by
  rw [degrees,degree]

theorem size (S : Finset K) :
    (graph S).card = (Fintype.card K)^2*((Fintype.card K)^2+128*S.card^2) := by
  have hand := handshake (graph S) simple
  simp_rw [incident_degree] at hand
  rw [Fintype.sum_sigma,Fintype.sum_option] at hand
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,cells] at hand
  simp [allowed] at hand
  apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
  rw [← hand]
  ring

end EpicFail.Pack
