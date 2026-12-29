import ReachabilityPreservers.Dynamic
import ReachabilityPreservers.Extremal
namespace ReachabilityPreservers
open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {G P : Graph V} {r : V → V}

structure Representatives (G : Graph V) (r : V → V) : Prop where
  up : ∀ x, Reach G x (r x)
  down : ∀ x, Reach G (r x) x
  agree : ∀ x y, Reach G x y → Reach G y x → r x = r y

omit [DecidableEq V] in
theorem representatives (G : Graph V) : ∃ r, Representatives G r := by
  let C := fun x => {y : V | Reach G x y ∧ Reach G y x}
  have ne (x) : (C x).Nonempty := ⟨x,.refl,.refl⟩
  refine ⟨fun x => (ne x).choose,fun x => (ne x).choose_spec.1,
    fun x => (ne x).choose_spec.2,fun a b u v => ?_⟩
  have eq : C a = C b := Set.ext fun _ =>
    ⟨fun z => ⟨v.trans z.1,z.2.trans u⟩,fun z => ⟨u.trans z.1,z.2.trans v⟩⟩
  have aux (X Y : Set V) (hx : X.Nonempty) (hy : Y.Nonempty) (e : X = Y) :
      hx.choose = hy.choose := by subst Y; rfl
  exact aux _ _ _ _ eq

def dag (G : Graph V) (r : V → V) := (rename r G).filter (fun z => z.1 ≠ z.2)

theorem compress {x y} (r : V → V) (u : Reach G x y) : Reach (dag G r) (r x) (r y) := by
  induction u with
  | refl => exact .refl
  | @tail x y _ e ih =>
    by_cases h : r x = r y
    · rw [← h]; exact ih
    exact ih.tail (mem_filter.mpr ⟨mem_image.mpr ⟨_,e,rfl⟩,h⟩)

variable [Fintype V]
noncomputable def ancestors (G : Graph V) (x : V) : Finset V := univ.filter fun v => Reach G v x

theorem dag_rank (c : Representatives G r) :
    Ranked (dag G r) (fun v => (ancestors G v).card) := by
  intro z hz
  obtain ⟨h,ne⟩ := mem_filter.mp hz
  obtain ⟨e,he,rfl⟩ := mem_image.mp h
  have f : Reach G (r e.1) (r e.2) := ((c.down _).tail he).trans (c.up _)
  have sub : ancestors G (r e.1) ⊆ ancestors G (r e.2) :=
    fun v hv => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2.trans f⟩
  apply card_lt_card ((ssubset_iff_of_subset sub).mpr _)
  refine ⟨r e.2,mem_filter.mpr ⟨mem_univ _,.refl⟩,fun t => ne ?_⟩
  exact c.agree _ _ (.single he) (((c.up _).trans (mem_filter.mp t).2).trans (c.down _))

theorem skeleton (G : Graph V) :
    ∃ K, K ⊆ G ∧ K.card ≤ 2 * Fintype.card V ∧
    ∀ x y, Reach G x y → Reach G y x → Reach K x y := by
  let Q := (univ : Graph V).filter (fun z => Reach G z.1 z.2 ∧ Reach G z.2 z.1)
  obtain ⟨K,h,m⟩ := minimal_exists G Q
  have go (x y) (a : Reach G x y) (b : Reach G y x) : Reach K x y :=
    h.2 (x,y) (mem_filter.mpr ⟨mem_univ _,a,b⟩) a
  refine ⟨K,h.1,internal_bound m (by rfl) ?_,go⟩
  intro e he
  obtain ⟨z,hz,u⟩ := m e he
  obtain ⟨a,b⟩ := (mem_filter.mp hz).2
  exact ((liftReach (erase_subset _ _) u.parts.2.2).trans (go _ _ b a)).trans
    (liftReach (erase_subset _ _) u.parts.1)

omit [Fintype V] in
theorem realize {B : Graph V} (h : B ⊆ dag G r) :
    ∃ E, E ⊆ G ∧ E.card ≤ B.card ∧
    ∀ z ∈ B, ∃ e ∈ E, (r e.1,r e.2) = z := by
  have a (z) (hz : z ∈ B) := mem_image.mp (mem_filter.mp (h hz)).1
  let w := fun z => if hz : z ∈ B then (a z hz).choose else z
  have b (z) (hz : z ∈ B) : w z ∈ G ∧ (r (w z).1,r (w z).2) = z := by
    simp only [w,hz,↓reduceDIte]
    exact (a z hz).choose_spec
  exact ⟨B.image w,image_subset_iff.mpr (fun z hz => (b z hz).1),card_image_le,
    fun z hz => ⟨w z,mem_image_of_mem _ hz,(b z hz).2⟩⟩

/-- Certificate tying the output to the actual retained contracted edges. -/
def Expansion (G : Graph V) (r : V → V) (B H : Graph V) :=
  ∃ K E : Graph V, H = K ∪ E ∧ K ⊆ G ∧ K.card ≤ 2 * Fintype.card V ∧
    (∀ x y, Reach G x y → Reach G y x → Reach K x y) ∧
    E ⊆ G ∧ E.card ≤ B.card ∧ ∀ z ∈ B, ∃ e ∈ E, (r e.1,r e.2) = z

theorem expand (c : Representatives G r) {B : Graph V}
    (h : Preserves (dag G r) B (rename r P)) :
    ∃ H, Expansion G r B H ∧ Preserves G H P ∧ H.card ≤ 2*Fintype.card V + B.card := by
  obtain ⟨K,sub,k,l⟩ := skeleton G
  obtain ⟨E,es,b,w⟩ := realize h.1
  have a (v) : Reach (K ∪ E) v (r v) := liftReach subset_union_left (l _ _ (c.up _) (c.down _))
  have d (v) : Reach (K ∪ E) (r v) v := liftReach subset_union_left (l _ _ (c.down _) (c.up _))
  refine ⟨K ∪ E,⟨K,E,rfl,sub,k,l,es,b,w⟩,⟨union_subset sub es,fun p hp u => ?_⟩,(card_union_le _ _).trans (Nat.add_le_add k b)⟩
  have t := h.2 (r p.1,r p.2) (mem_image.mpr ⟨p,hp,rfl⟩) (compress r u)
  refine (a _).trans ((substitute t ?_).trans (d _))
  intro z hz
  obtain ⟨e,he,rfl⟩ := w z hz
  exact ((d _).tail (mem_union_right _ he)).trans (a _)

omit [DecidableEq V] in
theorem rp_mono {p s a b : ℕ} (ha : a ≤ p) (hb : b ≤ s) (hs : s ≤ Fintype.card V)
    (cap : p ≤ s*Fintype.card V) : RP V a b ≤ RP V p s := by
  classical
  apply rp_le
  intro G P S pa sb src
  obtain ⟨T,st,_,ts⟩ := exists_subsuperset_card_eq (subset_univ S) (sb.le.trans hb)
    (by simpa using hs)
  have x : P ⊆ T ×ˢ univ := fun z hz => mem_product.mpr ⟨st (src _ hz),mem_univ _⟩
  obtain ⟨Q,pq,qs,qp⟩ := exists_subsuperset_card_eq x (pa.le.trans ha)
    (by rw [card_product,ts,card_univ]; exact cap)
  obtain ⟨H,h,b⟩ := rp_spec p s G Q T qp ts (fun _ hz => (mem_product.mp (qs hz)).1)
  exact ⟨H,⟨h.1,fun z hz => h.2 z (pq hz)⟩,b⟩

theorem condensed_run (G P : Graph V) (S : Finset V) (src : ∀ p ∈ P, p.1 ∈ S)
    (R k : ℕ) (upper : RP V P.card S.card ≤ R) :
    ∃ r : V → V, Representatives G r ∧
      let D := dag G r
      let Q := rename r P
      let T := S.image r
      let t := scans T
      Ranked D (fun v => (ancestors G v).card) ∧
      (∃ B b j, Run Q R k t D B b j) ∧
      (∀ B b j, Run Q R k t D B b j →
        (∃ H, Expansion G r B H ∧ Preserves G H P ∧ H.card ≤ 2*Fintype.card V + 2*R) ∧
        (b = false → j ≤ 6*k*G.card*S.card)) ∧
      0 < mass k D.card ∧
      2^k * failures Q R k D.card t D ≤ Fintype.card V ^ 2 * mass k D.card := by
  obtain ⟨r,c⟩ := representatives G
  let D := dag G r
  let Q := rename r P
  let T := S.image r
  have sub : D.card ≤ G.card := (card_filter_le _ _).trans card_image_le
  have small : T.card ≤ S.card := card_image_le
  obtain ⟨hs,cap⟩ := capacities P S src
  have z : RP V Q.card T.card ≤ R := (rp_mono card_image_le small hs cap).trans upper
  have source (p) (hp : p ∈ Q) : p.1 ∈ T := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    exact mem_image.mpr ⟨_,src e he,rfl⟩
  refine ⟨r,c,dag_rank c,run_exists _ _ _ _ _,fun B b j u => ?_,mass_pos _ _,?_⟩
  · obtain ⟨pres,size⟩ := run_spec Q T source z (scans T) u
    obtain ⟨H,f,h,hb⟩ := expand c pres
    obtain ⟨w,trace,eq⟩ := charged u
    refine ⟨⟨H,f,h,hb.trans (Nat.add_le_add_left size _)⟩,fun _ => ?_⟩
    rw [eq]
    calc
      _ ≤ 3*k*(2*D.card*T.card) := Nat.mul_le_mul_left _ (scan_bound _ _ trace)
      _ ≤ 3*k*(2*G.card*S.card) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ sub) small)
      _ = _ := by ring
  · apply (claim_two Q T source z (scans T) k _ D rfl).trans
    apply Nat.mul_le_mul_right
    simpa only [Fintype.card_prod,sq] using card_le_univ D

omit [DecidableEq V] in
theorem rp_linear (P : Graph V) (S : Finset V) (src : ∀ p ∈ P, p.1 ∈ S)
    (hn : 2 ≤ Fintype.card V) (hp : 1 ≤ P.card) :
    2*Fintype.card V + 2*RP V P.card S.card ≤ 6*RP V P.card S.card := by
  obtain ⟨hs,cap⟩ := capacities P S src
  obtain ⟨p,h⟩ := card_pos.mp hp
  have b := lower_rp (V := V) (by omega) (Parabola.sparse hn hp (card_pos.mpr ⟨_,src p h⟩) hs cap)
  omega

end ReachabilityPreservers
