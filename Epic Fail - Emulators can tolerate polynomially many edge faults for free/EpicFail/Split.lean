import EpicFail.Projection

noncomputable section
namespace EpicFail.Odd
variable {V : Type*} [DecidableEq V] {E : Edges V} {x : V} {e g : Sym2 V}

def slot (E : Edges V) (x : V) (e : Sym2 V) : ℕ :=
  if h : e ∈ incident E x then
    (Fintype.equivFinOfCardEq (Fintype.card_coe (incident E x)) ⟨e,h⟩).val
  else 0

theorem slot_le (E : Edges V) (x : V) (e : Sym2 V) :
    slot E x e ≤ (incident E x).card := by
  unfold slot
  split
  · exact Fin.isLt _ |>.le
  · exact Nat.zero_le _

theorem slot_inj (he : e ∈ incident E x) (hg : g ∈ incident E x)
    (eq : slot E x e = slot E x g) : e = g := by
  simp only [slot,dite_eq_left he,dite_eq_left hg] at eq
  exact congrArg Subtype.val
    ((Fintype.equivFinOfCardEq (Fintype.card_coe (incident E x))).injective (Fin.ext eq))

abbrev Clone (E : Edges V) (D : ℕ) :=
  (x : V) × Fin ((incident E x).card / D + 1)

def copyAt (E : Edges V) (D : ℕ) (e : Sym2 V) (x : V) : Clone E D :=
  ⟨x,slot E x e / D,Nat.lt_succ_of_le (Nat.div_le_div_right (slot_le E x e))⟩

def liftEdge (E : Edges V) (D : ℕ) (e : Sym2 V) :=
  Sym2.map (copyAt E D e) e

theorem project_back (E : Edges V) (D : ℕ) (e : Sym2 V) :
    Sym2.map Sigma.fst (liftEdge E D e) = e := by
  rw [liftEdge,Sym2.map_map]
  exact congrFun Sym2.map_id _

theorem clone_cap (E : Edges V) {D : ℕ} (hd : 0 < D) (a : Clone E D) :
    (incident (E.image (liftEdge E D)) a).card ≤ D := by
  let back := Sym2.map (Sigma.fst : Clone E D → V)
  let I := incident (E.image (liftEdge E D)) a
  have repr : ∀ z ∈ I, back z ∈ incident E a.1 ∧ slot E a.1 (back z)/D = a.2.val := by
    intro z hz
    obtain ⟨hz',ha⟩ := Finset.mem_filter.mp hz
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hz'
    unfold back
    rw [project_back]
    obtain ⟨x,hx,eq⟩ := Sym2.mem_map.mp ha
    change copyAt E D e x = a at eq
    rw [← eq]
    exact ⟨Finset.mem_filter.mpr ⟨he,hx⟩,rfl⟩
  rw [show (incident (E.image (liftEdge E D)) a).card = I.card by rfl]
  refine le_trans ?_ (Finset.card_range D).le
  refine Finset.card_le_card_of_injOn (fun z => slot E a.1 (back z) % D)
    (fun z _ => Finset.mem_range.mpr (Nat.mod_lt _ hd)) ?_
  intro z hz w hw eq
  dsimp only at eq
  obtain ⟨h1,e1⟩ := repr z hz
  obtain ⟨h2,e2⟩ := repr w hw
  apply project_inj (fun e _ => project_back E D e) (Finset.mem_filter.mp hz).1
    (Finset.mem_filter.mp hw).1
  apply slot_inj h1 h2
  rw [← Nat.div_add_mod (slot E a.1 (back z)) D,
    ← Nat.div_add_mod (slot E a.1 (back w)) D,e1,e2,eq]

variable [Fintype V]

theorem sum_degrees (E : Edges V) : (∑ x, (incident E x).card) ≤ E.card*2 := by
  unfold incident
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun e _ => ?_
  have eq : (Finset.univ.filter fun x => x ∈ e) = e.toFinset := by ext; simp
  rw [← Finset.card_filter,eq]
  obtain ⟨⟨u,v⟩,rfl⟩ := Three.endpoints e
  rw [Sym2.toFinset_mk_eq]
  exact Finset.card_le_two

theorem clone_order (E : Edges V) (D : ℕ) :
    Fintype.card (Clone E D) * D ≤ E.card*2 + Fintype.card V * D := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    smul_eq_mul,mul_one,add_mul,Finset.sum_mul]
  refine Nat.add_le_add_right (le_trans ?_ (sum_degrees E)) _
  exact Finset.sum_le_sum fun _ _ => Nat.div_mul_le_self _ _


omit [Fintype V] in
theorem partners_lift {D : ℕ} {B : Blocks V}
    (e : Sym2 V) :
    partners (lifted B (liftEdge E D)) (liftEdge E D e) ⊆
      (partners B e).image (liftEdge E D) := by
  have inj : Function.Injective (liftEdge E D) := fun x y eq =>
    (project_back E D x).symm.trans ((congrArg (Sym2.map Sigma.fst) eq).trans (project_back E D y))
  intro a ha
  rcases Finset.mem_union.mp ha with h|h
  · obtain ⟨⟨x,y⟩,hp,eq⟩ := Finset.mem_image.mp (Three.mem_row.mp h)
    obtain ⟨eq',rfl⟩ := Prod.mk.inj eq
    obtain rfl := inj eq'
    exact Finset.mem_image.mpr ⟨y,Finset.mem_union_left _ (Three.mem_row.mpr hp),rfl⟩
  · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hb,he⟩ := Finset.mem_filter.mp hp
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := Finset.mem_image.mp hb
    obtain rfl := inj he
    exact Finset.mem_image.mpr ⟨x,Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(x,y),Finset.mem_filter.mpr ⟨hxy,rfl⟩,rfl⟩),rfl⟩

theorem split_graph {r : Sym2 V → ℕ} {k D m : ℕ} {B : Blocks V}
    (simple : ∀ x, s(x,x) ∉ E) (hi : Set.InjOn r (E : Set (Sym2 V)))
    (hd : Double E r k B) (part : ∀ e ∈ E, (partners B e).card ≤ m)
    (pos : 0 < D) (size : E.card ≤ Fintype.card V * D) :
    Fintype.card (Clone E D) ≤ 3 * Fintype.card V ∧
    ∃ (J : Edges (Clone E D)) (r' : Sym2 (Clone E D) → ℕ) (B' : Blocks (Clone E D)),
      J.card = E.card ∧ (∀ x, s(x,x) ∉ J) ∧ Set.InjOn r' (J : Set _) ∧
      Double J r' k B' ∧ (∀ e ∈ J, (partners B' e).card ≤ m) ∧
      ∀ x, (incident J x).card ≤ D := by
  let L := liftEdge E D
  let π : Clone E D → V := Sigma.fst
  have h : ∀ a ∈ E, Sym2.map π (L a) = a := fun a _ => project_back E D a
  have back : ∀ e ∈ E.image L, Sym2.map π e ∈ E := by
    intro e he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
    rwa [h a ha]
  refine ⟨?_,E.image L,r ∘ Sym2.map π,lifted B L,Finset.card_image_of_injOn (lift_inj h),
    ?_,?_,lift_double simple h hd,?_,clone_cap E pos⟩
  · apply Nat.le_of_mul_le_mul_right _ pos
    exact (clone_order E D).trans (by rw [mul_assoc]; omega)
  · intro x hx
    exact simple (π x) (back _ hx)
  · intro a ha b hb eq
    exact project_inj h ha hb (hi (back a ha) (back b hb) eq)
  · intro e he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
    exact (Finset.card_le_card (partners_lift a)).trans
      (Finset.card_image_le.trans (part a ha))

end EpicFail.Odd
