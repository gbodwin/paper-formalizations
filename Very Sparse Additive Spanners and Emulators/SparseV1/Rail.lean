import SparseV1.Original

namespace SparseV1.Rail
open SimpleGraph Finset Original
attribute [local instance] Classical.propDecidable
abbrev V (B q : ℕ) := Fin B × Fin q
variable {B q : ℕ}

abbrev pos (u : V B q) : ℕ := u.1.val
abbrev role (u : V B q) : ℕ := u.2.val

def link (u v : V B q) : Prop :=
  (pos u = pos v ∧ role u = 1 ∧ role v ≠ 1) ∨
  (pos u + 1 = pos v ∧ role u = 1 ∧ role v = 0)

def base (B q : ℕ) : SimpleGraph (V B q) where
  Adj u v := link u v ∨ link v u
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨by intro u; unfold link;omega⟩

def adj (u v : V B q) : Prop :=
  (pos u = pos v ∧ ((role u = 1 ∧ role v ≠ 1) ∨ (role u ≠ 1 ∧ role v = 1))) ∨
  (pos u + 1 = pos v ∧ role u ≤ 1 ∧ role v = 0) ∨
  (pos v + 1 = pos u ∧ role v ≤ 1 ∧ role u = 0)

def input (B q : ℕ) : SimpleGraph (V B q) where
  Adj := adj
  symm := ⟨by intro u v;unfold adj;omega⟩
  loopless := ⟨by intro u; unfold adj;omega⟩

theorem ext {x y : V B q} (h : pos x = pos y) (h' : role x = role y) : x = y :=
  Prod.ext (Fin.ext h) (Fin.ext h')

theorem sub : base B q ≤ input B q := by
  intro u v
  change link u v ∨ link v u → adj u v
  unfold adj link
  omega

theorem leaf {x y : V B q} (h : adj x y) (hx : 2 ≤ role x) :
    pos x = pos y ∧ role y = 1 := by unfold adj at h;omega

theorem different {x y : V B q} (hne : x ≠ y) :
    pos x ≠ pos y ∨ role x ≠ role y :=
  or_iff_not_imp_left.mpr (fun h hx => hne (ext (not_not.mp h) hx))

theorem swap {x y : V B q} (h : adj x y) : adj y x := (input B q).symm.symm _ _ h

theorem turn {x y z : V B q} (h : adj x y) (k : adj y z)
    (hne : x ≠ z) (hskip : ¬adj x z) :
    role y = 0 ∨ 2 ≤ role x ∨ 2 ≤ role z := by
  have hh := different hne
  unfold adj at h k hskip
  omega

set_option maxHeartbeats 800000 in
theorem cut {x y z : V B q} (h : adj x y) (k : adj y z)
    (hne : x ≠ z) (hskip : ¬adj x z) :
    ∃ P : V B q → Prop, ¬ (P x ↔ P z) ∧
      ∀ u v, adj u v → u ≠ y → v ≠ y → (P u ↔ P v) := by
  rcases turn h k hne hskip with hy|hx|hz
  · refine ⟨fun u => pos u < pos y,?_,?_⟩
    · have hh := different hne
      unfold adj at h k hskip
      omega
    intro u v huv hu hv
    have hh := different hu
    have hh' := different hv
    clear h k hskip hne
    unfold adj at huv
    omega
  · refine ⟨fun u => u = x,by simp [Ne.symm hne],?_⟩
    intro u v huv hu hv
    obtain ⟨h1,h2⟩ := leaf h hx
    constructor
    · rintro rfl
      obtain ⟨ha,hb⟩ := leaf huv hx
      exact (hv (ext (by omega) (by omega))).elim
    · rintro rfl
      obtain ⟨ha,hb⟩ := leaf (swap huv) hx
      exact (hu (ext (by omega) (by omega))).elim
  refine ⟨fun u => u = z,by simp [hne],?_⟩
  intro u v huv hu hv
  obtain ⟨h1,h2⟩ := leaf (swap k) hz
  constructor
  · rintro rfl
    obtain ⟨ha,hb⟩ := leaf huv hz
    exact (hv (ext (by omega) (by omega))).elim
  · rintro rfl
    obtain ⟨ha,hb⟩ := leaf (swap huv) hz
    exact (hu (ext (by omega) (by omega))).elim

abbrev Geo (f : ℕ → V B q) (a b : ℕ) := Track (input B q) ⊥ f a b
variable {f g : ℕ → V B q} {a b i j c d : ℕ}

theorem interior (t : Geo f a b) (hi : a < i) (hj : i < b) :
    adj (f (i-1)) (f i) ∧ adj (f i) (f (i+1)) ∧
    f (i-1) ≠ f (i+1) ∧ ¬adj (f (i-1)) (f (i+1)) := by
  have hs := t.step (i := i-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (show 1 ≤ i by omega)] at hs
  refine ⟨hs,t.step hi.le hj,?_,?_⟩
  · intro h
    have he := t.inj
      (mem_Icc.mpr ⟨by omega,by omega⟩) (mem_Icc.mpr ⟨by omega,by omega⟩) h
    omega
  · intro h
    have he := t.metric (i-1) (i+1) (by omega) (by omega) hj
    rw [edist_eq_one_iff_adj.mpr h] at he
    have : 1 = i+1-(i-1) := by exact_mod_cast he
    omega

theorem noLeaf (t : Geo f a b) (hi : a < i) (hj : i < b) : role (f i) < 2 := by
  obtain ⟨h,k,ne,_⟩ := interior t hi hj
  by_contra! he
  obtain ⟨h1,h2⟩ := leaf (swap h) he
  obtain ⟨h3,h4⟩ := leaf k he
  exact ne (ext (by omega) (by omega))

theorem contact (t : Geo f a b) (hi : a ≤ i) (hj : i ≤ b) (h : role (f i) ≠ 0) :
    (f i).1 = (f a).1 ∨ (f i).1 = (f b).1 := by
  rcases hi.eq_or_lt with rfl|ha
  · exact Or.inl rfl
  rcases hj.eq_or_lt with rfl|hb
  · exact Or.inr rfl
  obtain ⟨h1,h2,ne,hn⟩ := interior t ha hb
  rcases turn h1 h2 ne hn with hx|hx|hx
  · contradiction
  · have eq : i-1 = a := by
      by_contra he
      exact hx.not_gt (noLeaf t (by omega) (by omega))
    left;rw [← eq];exact Fin.ext (leaf h1 hx).1.symm
  have eq : i+1 = b := by
    by_contra he
    exact hx.not_gt (noLeaf t (by omega) (by omega))
  right;rw [← eq]
  exact Fin.ext (leaf (swap h2) hx).1.symm

theorem constant_side (t : Geo f a b) (P : V B q → Prop) (y : V B q)
    (sep : ∀ u v, adj u v → u ≠ y → v ≠ y → (P u ↔ P v))
    (avoid : ∀ k ∈ Icc a b, f k ≠ y) (hab : a ≤ b) : P (f a) ↔ P (f b) := by
  induction b,hab using Nat.le_induction with
  | base => rfl
  | succ b h ih =>
    have sub : Icc a b ⊆ Icc a (b+1) := Icc_subset_Icc le_rfl (by omega)
    exact (ih (t.sub le_rfl (by omega)) (fun k hk => avoid k (sub hk))).trans
      (sep _ _ (t.step h (Nat.lt_succ_self _)) (avoid _ (mem_Icc.mpr ⟨h,by omega⟩))
        (avoid _ (mem_Icc.mpr ⟨by omega,le_rfl⟩)))

/-- Every internal vertex separates the endpoints. In particular an arbitrary
second geodesic joining those endpoints contains the same vertices. -/
theorem interval (t : Geo f a b) (s : Geo g c d)
    (ha : f a ∈ seg g c d) (hb : f b ∈ seg g c d) (hi : a ≤ i) (hj : i ≤ b) :
    f i ∈ seg g c d := by
  rcases hi.eq_or_lt with rfl|hl
  · exact ha
  rcases hj.eq_or_lt with rfl|hr
  · exact hb
  obtain ⟨hx,hy,hne,hskip⟩ := interior t hl hr
  obtain ⟨P,hP,sep⟩ := cut hx hy hne hskip
  have avoid (k) (hk : k ∈ Icc a b) (hki : k ≠ i) : f k ≠ f i :=
    fun eq => hki (t.inj hk (mem_Icc.mpr ⟨hl.le,hr.le⟩) eq)
  have left := constant_side (t.sub le_rfl (show i-1 ≤ b by omega)) P _ sep
    (fun k hk => avoid k (Icc_subset_Icc le_rfl (by omega) hk)
      (by have := (mem_Icc.mp hk).2;omega)) (by omega)
  have right := constant_side (t.sub (show a ≤ i+1 by omega) le_rfl) P _ sep
    (fun k hk => avoid k (Icc_subset_Icc (by omega) le_rfl hk)
      (by have := (mem_Icc.mp hk).1;omega)) hr
  by_contra hn
  have all (x) (hx : x ∈ seg g c d) : P (g c) ↔ P x := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    obtain ⟨hck,hkd⟩ := mem_Icc.mp hk
    apply constant_side (s.sub le_rfl hkd) P _ sep _ hck
    intro j hj he
    exact hn (mem_image.mpr ⟨j,Icc_subset_Icc le_rfl hkd hj,he⟩)
  exact hP (left.symm.trans ((all _ ha).symm.trans ((all _ hb).trans right.symm)))

noncomputable def paths (B q d : ℕ) : Family (V B q) := by
  classical
  exact univ.filter fun P => ∃ f a b, Geo f a b ∧ a ≤ b ∧ b-a ≤ d ∧ P = seg f a b

theorem belongs (P : Finset (V B q)) :
    P ∈ paths B q d ↔ ∃ f a b, Geo f a b ∧ a ≤ b ∧ b-a ≤ d ∧ P = seg f a b := by
  simp [paths]

theorem catalogue (B q d : ℕ) : Catalogue (input B q) (paths B q d) d := by
  intro P hp
  obtain ⟨f,a,b,t,_,hd,rfl⟩ := (belongs P).mp hp
  refine ⟨⊥,f,a,b,rfl,t,hd,?_⟩
  intro Q hQ i hi j hj hx hy k hik hkj
  obtain ⟨g,l,r,s,_,_,rfl⟩ := (belongs Q).mp hQ
  exact interval (t.sub (mem_Icc.mp hi).1 (mem_Icc.mp hj).2) s hx hy hik hkj

theorem coherent (t : Geo f a b) (s : Geo g c d)
    (h1 : f a = g c) (h2 : f b = g d) (hab : a ≤ b) (hcd : c ≤ d) :
    seg f a b = seg g c d := by
  have ha : f a ∈ seg f a b := mem_image_of_mem _ (mem_Icc.mpr ⟨le_rfl,hab⟩)
  have hb : f b ∈ seg f a b := mem_image_of_mem _ (mem_Icc.mpr ⟨hab,le_rfl⟩)
  have hc : g c ∈ seg g c d := mem_image_of_mem _ (mem_Icc.mpr ⟨le_rfl,hcd⟩)
  have hd : g d ∈ seg g c d := mem_image_of_mem _ (mem_Icc.mpr ⟨hcd,le_rfl⟩)
  apply Subset.antisymm
  · intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact interval t s (h1.symm ▸ hc) (h2.symm ▸ hd) (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
  intro v hv
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
  exact interval s t (h1 ▸ ha) (h2 ▸ hb) (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
end SparseV1.Rail
