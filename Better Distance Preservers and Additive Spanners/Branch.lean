import Denominator
namespace Better.Branch
open Finset
variable {V : Type*} [Fintype V] {G : SimpleGraph V} (π : Scheme G) (P : Arcs V)

def uses (p e : V × V) : Prop :=
  ∃ i < (π p).n, ((π p).w.atV i,(π p).w.atV (i+1)) = e

noncomputable def directed : Arcs V := by
  classical
  exact univ.filter fun e => ∃ p ∈ P, uses π p e

theorem mem {e : V × V} : e ∈ directed π P ↔ ∃ p ∈ P, uses π p e := by
  classical simp [directed]

/-- Definition 5, the two relative complements are both required. -/
def Event (e f : V × V) : Prop :=
  e.2 = f.2 ∧ e ≠ f ∧ ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧
    uses π p e ∧ ¬uses π q e ∧ uses π q f ∧ ¬uses π p f

theorem unique_incoming {p e f : V × V} (h : e.2 = f.2)
    (u : uses π p e) (v : uses π p f) : e = f := by
  obtain ⟨i,hi,rfl⟩ := u
  obtain ⟨j,hj,rfl⟩ := v
  have c := (π p).w.inj (Subset.refl _) (π p).sh (i := i+1) (j := j+1) hi hj h
  rw [Nat.succ.inj c]

theorem event_iff {e f : V × V} : Event π P e f ↔
    (e ∈ directed π P ∧ f ∈ directed π P) ∧ e.2 = f.2 ∧ e ≠ f := by
  constructor
  · rintro ⟨h,ne,p,hp,q,hq,_,a,_,b,_⟩
    exact ⟨⟨(mem π P).mpr ⟨p,hp,a⟩,(mem π P).mpr ⟨q,hq,b⟩⟩,h,ne⟩
  rintro ⟨⟨u,v⟩,h,ne⟩
  obtain ⟨p,hp,a⟩ := (mem π P).mp u
  obtain ⟨q,hq,b⟩ := (mem π P).mp v
  refine ⟨h,ne,p,hp,q,hq,?_,a,fun c => ne (unique_incoming π h c b),
    b,fun c => ne (unique_incoming π h a c)⟩
  rintro rfl
  exact ne (unique_incoming π h a b)

noncomputable def events : Finset ((V × V) × (V × V)) := by
  classical
  exact univ.filter fun z => Event π P z.1 z.2

theorem count [DecidableEq V] : events π P =
    ((directed π P) ×ˢ (directed π P)).filter (fun e => e.1.2 = e.2.2 ∧ e.1 ≠ e.2) := by
  classical
  ext e
  simp [events,event_iff]

/-- Lemma 7, counting ordered pairs of incoming arcs. -/
theorem lemma_seven : ((overlay π P).ncard:ℝ) ≤
    3*((Fintype.card V:ℝ)+((Fintype.card V:ℝ)*(events π P).card)^(1/2:ℝ)) := by
  classical
  have sub : overlay π P ⊆ (fun e : V × V => s(e.1,e.2)) '' (directed π P : Set _) := by
    rintro _ ⟨p,hp,i,hi,rfl⟩
    exact ⟨(_, _),(mem π P).mpr ⟨p,hp,i,hi,rfl⟩,rfl⟩
  have m : (overlay π P).ncard ≤ (directed π P).card := by
    simpa using (Set.ncard_le_ncard sub).trans Set.ncard_image_le
  apply (Nat.cast_le.mpr m).trans
  apply cluster_rate
  rw [count]
  exact (collision_bound (directed π P) Prod.snd).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by decide)) _))
end Better.Branch
