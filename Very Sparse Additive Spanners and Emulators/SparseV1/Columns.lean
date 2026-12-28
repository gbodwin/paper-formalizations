import SparseV1.Chain
namespace SparseV1.Rail
open SimpleGraph Finset Original
attribute [local instance] Classical.propDecidable
variable {B q : ℕ} (hq : 5 ≤ q)
def col (q : ℕ) (i : Fin B) : Finset (V B q) := univ.image fun r => (i,r)
def cols (B q : ℕ) := (univ : Finset (Fin B)).image (col q)
def rung (i : Fin B) : Finset (V B q) := {Y hq i,Z hq i}
def strips (B : ℕ) := (univ : Finset (Fin B)).image (rung hq)

@[simp] theorem in_col {x : V B q} {i : Fin B} : x ∈ col q i ↔ x.1 = i := by
  cases x;simp [col,eq_comm]

theorem in_rung {i : Fin B} {x : V B q} (h : x ∈ rung hq i) :
    x.1 = i ∧ role x ≠ 0 := by
  simp only [rung,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl <;> simp [Y,Z,role]

theorem covered (x : V B q) : x ∈ area (cols B q) :=
  mem_biUnion.mpr ⟨_,mem_image_of_mem _ (mem_univ x.1),in_col.mpr rfl⟩

include hq in
theorem clustering (B : ℕ) : Clustering (input B q) q (cols B q) := by
  constructor
  · intro c hc
    obtain ⟨i,_,rfl⟩ := mem_image.mp hc
    refine ⟨?_,Y hq i,in_col.mpr rfl,?_⟩
    · rw [col,card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
      simp
    intro x hx hn
    apply sub
    apply spoke hq _ _ (in_col.mp hx)
    exact fun h => hn (ext (congrArg Fin.val (in_col.mp hx)) h)
  · intro c hc u hu ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hc
    obtain ⟨j,_,rfl⟩ := mem_image.mp hu
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    exact ne (congrArg (col q) ((in_col.mp hx).symm.trans (in_col.mp hx')))
  exact fun u hu => (hu (covered u)).elim

theorem oneEdge {x y : V B q} (h : (input B q).Adj x y) :
    {x,y} ∈ paths B q q := by
  obtain ⟨f,hx,hy,t⟩ := track_exists (bot_le : (⊥ : SimpleGraph _) ≤ input B q) h.reachable
  have hl : (input B q).dist x y = 1 := by
    have he := h.reachable.coe_dist_eq_edist.trans (edist_eq_one_iff_adj.mpr h)
    exact_mod_cast he
  rw [hl] at hy t
  refine (belongs _).mpr ⟨f,0,1,t,by omega,?_,?_⟩
  · have := x.2.isLt;omega
  suffices Icc 0 1 = ({0,1} : Finset ℕ) by simp [seg,this,hx,hy]
  ext i;simp;omega

theorem all_strips (B : ℕ) :
    History (paths B q q) (cols B q) 1 (strips hq B) := by
  unfold strips
  generalize (univ : Finset (Fin B)) = T
  induction T using Finset.induction_on with
  | empty => rw [image_empty];exact .start
  | @insert i T hi ih =>
    rw [image_insert]
    apply History.add (P := rung hq i) ih (oneEdge (sub (spoke hq i (Z hq i) rfl (by exact (by decide : 2 ≠ 1)))))
    have miss (x : V B q) (h : x.1 = i) : x ∉ area (T.image (rung hq)) := by
      intro hx
      obtain ⟨P,hP,hx⟩ := mem_biUnion.mp hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hP
      have eq := h.symm.trans (in_rung hq hx).1
      exact hi (eq.symm ▸ hj)
    constructor
    · suffices meet (T.image (rung hq)) (rung hq i) = ∅ by simp [this]
      apply eq_empty_iff_forall_notMem.mpr
      intro c hc
      obtain ⟨hC,x,hx,hp⟩ := mm.mp hc
      exact miss x (in_rung hq hp).1 (mem_biUnion.mpr ⟨c,hC,hx⟩)
    suffices meet (clean (cols B q) (T.image (rung hq))) (rung hq i) = {col q i} by simp [this]
    ext c
    rw [mm,mem_singleton]
    constructor
    · rintro ⟨hc,x,hx,hp⟩
      obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_sdiff.mp hc).1
      exact congrArg (col q) ((in_col.mp hx).symm.trans (in_rung hq hp).1)
    rintro rfl
    refine ⟨mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ i),?_⟩,Y hq i,in_col.mpr rfl,
      mem_insert_self _ _⟩
    intro h
    obtain ⟨_,x,hx,ha⟩ := mm.mp h
    exact miss x (in_col.mp hx) ha

theorem no_clean (B : ℕ) : clean (cols B q) (strips hq B) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro c hc
  obtain ⟨hC,hne⟩ := mem_sdiff.mp hc
  obtain ⟨i,_,rfl⟩ := mem_image.mp hC
  exact hne (mm.mpr ⟨mem_image_of_mem _ (mem_univ i),Y hq i,in_col.mpr rfl,
    mem_biUnion.mpr ⟨rung hq i,mem_image_of_mem _ (mem_univ i),mem_insert_self _ _⟩⟩)

theorem stopped (B : ℕ) : Stopped (paths B q q) (cols B q) (strips hq B) 1 := by
  intro P _ he
  have := he.2
  simp [no_clean,meet] at this

theorem atMostTwo {f : ℕ → V B q} {a b : ℕ} (t : Geo f a b) :
    (meet (strips hq B) (seg f a b)).card ≤ 2 := by
  have hs : meet (strips hq B) (seg f a b) ⊆ {rung hq (f a).1,rung hq (f b).1} := by
    intro P hp
    obtain ⟨hP,x,hx,hseg⟩ := mm.mp hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hP
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hseg
    obtain ⟨he,hn⟩ := in_rung hq hx
    rcases contact t (mem_Icc.mp hk).1 (mem_Icc.mp hk).2 hn with h|h
    · exact mem_insert.mpr (Or.inl (congrArg (rung hq) (he.symm.trans h)))
    exact mem_insert.mpr (Or.inr (mem_singleton.mpr (congrArg (rung hq) (he.symm.trans h))))
  exact (card_le_card hs).trans ((card_insert_le _ _).trans (by simp))

theorem retained {P : Finset (V B q)} (hp : P ∈ strips hq B) {u v : V B q}
    (hu : u ∈ P) (_hv : v ∈ P) (h : (input B q).Adj u v) : (base B q).Adj u v := by
  by_contra hn
  exact (in_rung hq (show u ∈ rung hq (u.1) by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    rwa [(in_rung hq hu).1])).2 (detour h hn).1.1
end SparseV1.Rail
