prelude
import Grid
/-! Arbitrary terminal cardinalities by projecting a grid with balanced fibers. -/
namespace Pad
open JointCover Fabric Grid
variable {V X E A J : Type} {b t T : Nat}

theorem index [BEq X] [LawfulBEq X] {l : List X} (hn : l.Nodup) {i : Nat} (hi : i < l.length) :
    l.idxOf l[i] = i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp hn
    cases i with
    | zero => simp
    | succ i =>
      have hi' : i < xs.length := by simpa using hi
      have ne : x ≠ xs[i] := fun he => hx (he.symm ▸ List.getElem_mem hi')
      simp [List.idxOf_cons,ne,ih ht hi']

variable [DecidableEq V]
abbrev Word := List Nat

variable {pool : List Word}
def project (xs : List V) (hv : 0 < xs.length) (pool : List Word) (w : Word) :=
  xs[pool.idxOf w % xs.length]'(Nat.mod_lt _ hv)

def encode (xs : List V) (pool : List Word) (v : V) :=
  pool[xs.idxOf v]?.getD []

omit [DecidableEq V] in
theorem onto_mem (xs : List V) (hv : 0 < xs.length) (w : Word) :
    project xs hv pool w ∈ xs := List.getElem_mem _

theorem encode_spec {xs : List V} (hv : 0 < xs.length) (hnodes : pool.Nodup) (hs : xs.length ≤ pool.length)
    {v : V} (hm : v ∈ xs) :
    encode xs pool v ∈ pool ∧ project xs hv pool (encode xs pool v) = v := by
  have h := List.idxOf_lt_length_iff.mpr hm
  have hi : xs.idxOf v < pool.length := Nat.lt_of_lt_of_le h hs
  unfold encode
  rw [List.getElem?_eq_getElem hi]
  simp only [Option.getD_some]
  refine ⟨List.getElem_mem _, ?_⟩
  unfold project
  have ix := index hnodes hi
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem,ix,Nat.mod_eq_of_lt h,List.getElem?_eq_getElem h,List.getElem_idxOf h]

theorem multiplicity {xs : List V} (hv : 0 < xs.length) (hu : xs.Nodup)
    (hnodes : pool.Nodup) (hs : pool.length ≤ xs.length*b) (v : V) :
    mass pool (fun w => hit v (project xs hv pool w)) ≤ b := by
  apply fiber_bound hnodes
    (fun z => pool[xs.idxOf v + xs.length*z]?.getD [])
  · intro w _
    unfold hit; split <;> decide
  intro w hw hne
  have hx : project xs hv pool w = v := by
    by_cases h : project xs hv pool w = v
    · exact h
    · exact False.elim (hne (ite_eq_right h))
  subst v
  have hi := List.idxOf_lt_length_iff.mpr hw
  refine ⟨pool.idxOf w / xs.length, Nat.div_lt_of_lt_mul ?_, ?_⟩
  · exact Nat.lt_of_lt_of_le hi hs
  · unfold project
    rw [index hu _,Nat.mod_add_div,List.getElem?_eq_getElem hi]
    exact List.getElem_idxOf hi


def via (f : X → V) (g : A → X × X) (a : A) : V × V :=
  (f (g a).1, f (g a).2)

omit [DecidableEq V] in
theorem push_walk {g : A → X × X} (f : X → V) {x y : X} {p : List A}
    (ht : Trail g x y p) : Trail (via f g) (f x) (f y) p := by
  induction ht with
  | stay x => exact .stay _
  | step a => exact .step a
  | flip _ ih => exact .flip ih
  | join _ _ ih ij => exact .join ih ij

theorem project_degree [DecidableEq X] {g : A → X × X} {links : List A}
    {xs : List X} (f : X → V) (v : V)
    (hs : ∀ a ∈ links, (g a).1 ∈ xs ∧ (g a).2 ∈ xs)
    {r : Nat} (hr : ∀ x, load g links x ≤ r)
    (hm : mass xs (fun x => hit v (f x)) ≤ b) :
    load (via f g) links v ≤ b*r := by
  let w := fun (a : A) (x : X) => hit v (f x) * incident g x a
  calc
    _ ≤ mass links (fun a => mass xs (w a)) := by
      apply mono
      intro a ha
      by_cases h : f (g a).1 = v
      · simpa [via,incident,w,hit,h] using summand (hs a ha).1 (w a)
      by_cases hy : f (g a).2 = v
      · simpa [via,incident,w,hit,hy] using summand (hs a ha).2 (w a)
      · simp [via,incident,h,hy]
    _ = mass xs (fun x => mass links (fun a => w a x)) := swapMass links xs w
    _ ≤ mass xs (fun x => hit v (f x) * r) := by
      apply mono
      intro x _
      by_cases h : f x = v
      · simpa [w,hit,h,load] using hr x
      · simp [w,hit,h,mconst]
    _ ≤ _ := by rw [mscale]; exact Nat.mul_le_mul_right _ hm

theorem project_router [DecidableEq X] [DecidableEq E] [DecidableEq A]
    {phys : E → V × V} {g : A → X × X} {links : List A}
    {sx : X → Bool} {sv : V → Bool} (f : X → V) (lift : V → X)
    (hi : ∀ v, sv v = true → sx (lift v) = true ∧ f (lift v) = v)
    {k R c R' c' : Nat} (hr : R ≤ R') (hc : c ≤ c')
    (router : Router (via lift phys) g sx links k R c) :
    Router phys (via f g) sv links k R' c' := by
  intro D hs hd
  have hends : ∀ e ∈ D, sv (phys e).1 = true ∧ sv (phys e).2 = true :=
    fun e he => Bool.and_eq_true_iff.mp (hs e he)
  have hsup : ∀ e ∈ D, inside sx (via lift phys e) = true := by
    intro e he
    obtain ⟨hx,hy⟩ := hends e he
    exact Bool.and_eq_true_iff.mpr ⟨(hi _ hx).1,(hi _ hy).1⟩
  have hcap : ∀ x, load (via lift phys) D x ≤ k := by
    intro x
    apply Nat.le_trans _ (hd (f x))
    apply mono
    intro e he
    obtain ⟨hx,hy⟩ := hends e he
    unfold incident via
    simp only
    split
    next h =>
      have h' : (phys e).1 = f x ∨ (phys e).2 = f x := by
        rcases h with ex | ey
        · exact .inl ((hi _ hx).2.symm.trans (congrArg f ex))
        · exact .inr ((hi _ hy).2.symm.trans (congrArg f ey))
      simp [h']
    next => exact Nat.zero_le _
  obtain ⟨p,hp,hcount,hcong⟩ := router D hsup hcap
  -- Discard requests added by a router outside the prescribed support.
  let q := p.filter (fun j => inside sv (phys j.1))
  refine ⟨q,?_,?_,?_⟩
  · intro j hj
    obtain ⟨hj,h⟩ := List.mem_filter.mp hj
    obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨ht,hl,hsub⟩ := hp j hj
    have h' := push_walk f ht
    simp only [via] at h'
    rw [(hi _ hx).2,(hi _ hy).2] at h'
    exact ⟨h',Nat.le_trans hl hr,hsub⟩
  · intro e
    by_cases he : e ∈ D
    · apply Nat.le_trans (hcount e)
      have hx := hs e he
      unfold q
      clear hp hcount hcong
      induction p with
      | nil => exact Nat.le_refl _
      | cons j p ih =>
        rw [List.filter_cons,mcons]
        split
        · rw [mcons]; exact Nat.add_le_add_left ih _
        next hn =>
          have heq : j.1 ≠ e := fun eq => hn (eq.symm ▸ hx)
          simpa [hit,heq] using ih
    · calc
        _ ≤ mass D (fun _ => 0) := by
          apply mono
          intro a ha
          have hne : a ≠ e := fun eq => he (eq ▸ ha)
          simp [hit,hne]
        _ ≤ _ := by simp [mconst]
  · intro a
    apply Nat.le_trans _ (Nat.le_trans (hcong a) hc)
    unfold used q
    rw [mjoin,mjoin]
    exact filter_mass _ _ _


omit [DecidableEq V] in
theorem rewrite_trail {g g' : A → V × V} {x y : V} {p : List A} (ht : Trail g x y p)
    (he : ∀ a ∈ p, g a = g' a) : Trail g' x y p := by
  induction ht with
  | stay x => exact .stay _
  | step a => rw [he a (by simp)]; exact .step _
  | flip _ ih => exact .flip (ih he)
  | join _ _ ih ij =>
    exact .join (ih (fun a ha => he a (by simp [ha]))) (ij (fun a ha => he a (by simp [ha])))

theorem rewrite_router [DecidableEq E] [DecidableEq A] {phys : E → V × V} {g g' : A → V × V}
    {links : List A} {S : V → Bool} {k R c : Nat}
    (he : ∀ a ∈ links, g a = g' a) (hr : Router phys g S links k R c) :
    Router phys g' S links k R c := by
  intro D hs hd
  obtain ⟨p,hp,hc,hq⟩ := hr D hs hd
  refine ⟨p,?_,hc,hq⟩
  intro j hj
  obtain ⟨ht,hl,hm⟩ := hp j hj
  exact ⟨rewrite_trail ht (fun a ha => he a (hm a ha)),hl,hm⟩

structure Clusters (J V : Type) (b T : Nat) where
  nodes : J → List V
  distinct : ∀ j, (nodes j).Nodup
  nonempty : ∀ j, 0 < (nodes j).length
  small : ∀ j, (nodes j).length ≤ b^T
  dyadic : ∃ p, b = 2^p

variable (B : Clusters J V b T) (j : J)

noncomputable section
def shape : Chart b T (B.nodes j).length :=
  Classical.choice (B.dyadic.elim fun _ he => chart_exists he (B.nonempty j) (B.small j))
def grids (_ : J) := (shape B j).box
def links := wires (grids B j) j
def member (v : V) := decide (v ∈ B.nodes j)
def proj := project (B.nodes j) (B.nonempty j) (shape B j).box.nodes
def physical (a : Wire J Word) :=
  via (proj B a.1) (ends (grids B a.1)) a

omit [DecidableEq V] in
theorem tag (a : Wire J Word) (ha : a ∈ links B j) : a.1 = j := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := mem_wires (grids B j) j ha
  rfl

omit [DecidableEq V] in
theorem local_edges (a : Wire J Word) (ha : a ∈ links B j) :
    via (proj B j) (ends (grids B j)) a = physical B a := by
  unfold physical
  rw [tag B j a ha]

omit [DecidableEq V] in
theorem local_support (a : Wire J Word) (ha : a ∈ links B j) :
    (physical B a).1 ∈ B.nodes j ∧ (physical B a).2 ∈ B.nodes j := by
  rw [← local_edges B j a ha]
  exact ⟨onto_mem _ (B.nonempty j) _,onto_mem _ (B.nonempty j) _⟩

variable [DecidableEq J]
theorem local_router [DecidableEq E] (phys : E → V × V) :
    Router phys (physical B) (member B j) (links B j) b (2*T) (2*T) := by
  have hT := (shape B j).limit
  have hs := (shape B j).enough
  have hc := Nat.mul_le_mul_left 2 hT
  apply rewrite_router (local_edges B j)
  let g := encode (B.nodes j) (shape B j).box.nodes
  apply project_router (proj B j) g _ (Nat.mul_le_mul_left 2 hT)
    hc (grid_router (grids B j) j (via g phys))
  intro v hv
  obtain ⟨hx,hy⟩ := encode_spec (B.nonempty j) (shape B j).box.distinct hs (of_decide_eq_true hv)
  refine ⟨?_,hy⟩
  simp only [here,decide_eq_true_eq]
  exact hx

theorem local_degree (v : V) :
    load (physical B) (links B j) v ≤ present (member B j) v * (2*(T*(b+b))) := by
  by_cases hv : v ∈ B.nodes j
  · rw [show present (member B j) v = 1 by simp [present,member,hv], Nat.one_mul]
    have hs := (shape B j).twice
    have hr : ∀ x, load (ends (grids B j)) (links B j) x ≤ T*(b+b) := by
      intro x
      apply Nat.le_trans (degree (grids B j) j x)
      have h := (shape B j).limit
      unfold present
      split
      · rw [Nat.one_mul]
        exact Nat.mul_le_mul_right _ h
      · simp
    apply Nat.le_trans _ (project_degree (proj B j) v _ hr (multiplicity
      (B.nonempty j) (B.distinct j) (shape B j).box.distinct hs v))
    · apply mono
      intro a ha
      unfold incident
      rw [local_edges B j a ha]
      exact Nat.le_refl _
    · intro a ha
      obtain ⟨i,hi,x,hx,c,hc,rfl⟩ := mem_wires (grids B j) j ha
      exact ⟨hx,(grids B j j).closed i hi x hx c hc⟩
  · calc
      _ ≤ mass (links B j) (fun _ => 0) := by
        apply mono
        intro a ha
        obtain ⟨hx,hy⟩ := local_support B j a ha
        have hn : (physical B a).1 ≠ v := fun eq => hv (eq ▸ hx)
        have hm : (physical B a).2 ≠ v := fun eq => hv (eq ▸ hy)
        simp [incident,hn,hm]
      _ ≤ _ := by simp [mconst]


variable [DecidableEq E] {phys : E → V × V} {G : List E} {js : List J}
  {q h W L C f m u : Nat}

structure Geometry (phys : E → V × V) (G : List E) (js : List J)
    (B : Clusters J V b T) (q h : Nat) : Prop where
  distinct : js.Nodup
  covers : ∀ e ∈ G, ∃ j ∈ js, inside (member B j) (phys e) = true
  overlap : ∀ v, mass js (fun j => present (member B j) v) ≤ q
  diameter : ∀ j ∈ js, ∀ x ∈ B.nodes j, ∀ y ∈ B.nodes j, AtMost phys G h (x,y)

theorem padded_cover (geo : Geometry phys G js B q h) :
    Cover phys (physical B) G js (fun z => member B z) (links B) Prod.fst q
      (2*(T*(b+b))) h b (2*T) (2*T) := by
  refine ⟨geo.distinct,fun z _ => tag B z,uniqJoin geo.distinct Prod.fst
      (fun z => wires_unique (grids B z) z) (tag B),geo.covers,?_,geo.overlap,
      fun z _ => local_degree B z,fun z _ => local_router B z phys⟩
  intro z hz a ha
  obtain ⟨hx,hy⟩ := local_support B z a ha
  exact geo.diameter z hz _ hx _ hy

/-- A host guarantee quantified over arbitrary short labelled integral demands. -/
def AllShort (phys : E → V × V) (G : List E) (h W L C : Nat) : Prop :=
  ∀ (A : Type) (ends : A → V × V), HostRouter phys ends G h W L C

theorem padded_embedding {vs : List V} (hv : ∀ v, v ∈ vs)
    (geo : Geometry phys G js B q h)
    (host : AllShort phys G h W L C) (hw : q*(2*(T*(b+b))) ≤ W)
    {demand : Nat} (hk : f*demand ≤ b) :
    ∃ H : List E, (∀ e ∈ H, e ∈ G) ∧ H.length ≤ vs.length * (q*(2*(T*(b+b)))) * L ∧
      ∀ F : List E, (∀ e ∈ F, e ∈ G) → (∀ v, load phys F v ≤ f) →
        ∃ p, Routes phys phys F H demand (2*T*L) (C*(2*T)) p :=
  joint_embedding hv (padded_cover B geo) (host _ _) hw hk

theorem padded_transfer {vs : List V} (K : List E) (hv : ∀ v, v ∈ vs)
    (inj : ∀ e e', phys e = phys e' → e = e')
    (geo : Geometry phys G js B q h)
    (host : AllShort phys G h W L C) (hw : q*(2*(T*(b+b))) ≤ W)
    (hm : 1 < m) (hsize : vs.length ≤ m^(20*u))
    (hk : f*(m*(C*(2*T))) ≤ b)
    (hf : 1 ≤ f) (hc : 0 < C*(2*T)) (hl : 1 ≤ 2*T*L) :
    ∃ H : List E, H.length ≤ K.length + vs.length * (q*(2*(T*(b+b)))) * L ∧
      FaultSpanner phys (K ++ G) H f ((2*T*L)^(40*u+2)) :=
  finite_transfer K hv inj (padded_cover B geo) (host _ _) hw hm hsize hk hf hc hl
end
end Pad

