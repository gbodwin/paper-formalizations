import UniqueShortestPaths.DualBase

/-! Relating the face and side occurrences before and after sewing.
We retain the sheet coordinate of the start of every ordinary side. -/
noncomputable section
namespace UniqueShortestPaths.Twist
open scoped Classical Fin.NatCast
open Transport Finset
variable {I V J U : Type*} {P Q : I → Path V} {C G : J → Path U}
    {m : Pairing P Q} {w : Side P → ℕ} {n : ℕ} [NeZero n] {b : Pairing C G}

structure Cover (m : Pairing P Q) (w : Side P → ℕ) (n : ℕ) [NeZero n] (b : Pairing C G) where
  idx : J → I
  x : U → V
  y : U → Fin n
  key : Side C → Side P × Fin n
  inj : Function.Injective key
  face : ∀ s, (key s).1.1 = idx s.1
  mate : ∀ s, (m.matchSide (key s).1).1 = idx (b.matchSide s).1
  left : ∀ k, (C k).relabel x = P (idx k)
  right : ∀ k, (G k).relabel x = Q (idx k)
  colsum : ∀ k, (∑ j, w (key ⟨k,j⟩).1) = ∑ j, w ⟨idx k,j⟩
  graysum : ∀ k, (∑ j, w (key (b.matchSide.symm ⟨k,j⟩)).1) = ∑ j, w (m.matchSide.symm ⟨idx k,j⟩)
  sides : ∀ s, Prod.map (fun t => (x t,y t)) (fun t => (x t,y t)) (label C s) =
    (((label P (key s).1).1,(key s).2),((label P (key s).1).2,(key s).2 + ↑(w (key s).1)))

namespace Cover
variable (t : Cover m w n b)

def go (d : Side P) (x z : U) := ∃ s, (t.key s).1 = d ∧ label C s = (x,z)

theorem inc {d x z} (h : t.go d x z) : t.y z = t.y x + ↑(w d) := by
  obtain ⟨s,rfl,h⟩ := h
  have hh := t.sides s
  rw [h] at hh
  exact (Prod.mk.inj (Prod.mk.inj hh).2).2.trans
    (congrArg (fun u : Fin n => u + (↑(w (t.key s).1) : Fin n)) (Prod.mk.inj (Prod.mk.inj hh).1).2.symm)

theorem next {d x z z'} (h : t.go d x z) (h' : t.go d x z') : z = z' := by
  obtain ⟨s,rfl,hs⟩ := h
  obtain ⟨r,hr,he⟩ := h'
  have eq (s : Side C) : t.y (label C s).1 = (t.key s).2 :=
    (Prod.mk.inj (Prod.mk.inj (t.sides s)).1).2
  have hkey : r = s := t.inj (Prod.ext hr (by rw [← eq,← eq,hs,he]))
  subst r
  exact (Prod.mk.inj (hs.symm.trans he)).2

theorem over {d x z} (h : t.go d x z) : label P d = (t.x x,t.x z) := by
  obtain ⟨s,rfl,hs⟩ := h
  have hh := t.sides s
  rw [hs] at hh
  exact Prod.ext (Prod.mk.inj (Prod.mk.inj hh).1).1.symm
    (Prod.mk.inj (Prod.mk.inj hh).2).1.symm

theorem first_unique (hp : ∀ i, (P i).Simple) {d e : Side P} (hi : d.1 = e.1)
    (hh : (label P d).1 = (label P e).1) : d = e := by
  obtain ⟨i,j⟩ := d
  obtain ⟨k,l⟩ := e
  change i = k at hi
  subst k
  have hin : Function.Injective (P i).corner :=
    List.nodup_ofFn.mp (by rw [Path.corner_list]; exact hp i)
  change ((P i).sides.get j).1 = ((P i).sides.get l).1 at hh
  rw [← Path.endpoints,← Path.endpoints] at hh
  obtain rfl : j = l := Fin.castSucc_injective _ (hin hh)
  rfl

theorem single (hp : ∀ i, (P i).Simple) (hq : ∀ i, (Q i).Simple) :
    singleStep t.go (spine P) ∧ singleStep t.go (partner m) := by
  constructor
  · intro d e x z z' he hd hh
    have eq := first_unique hp (d := d) (e := e) he (by rw [t.over hd,t.over hh])
    subst e
    exact t.next hd hh
  intro d e x z z' he hd hh
  have eq := first_unique hq (d := m.matchSide d) (e := m.matchSide e) he
    (by rw [← m.same,← m.same,t.over hd,t.over hh])
  obtain rfl := m.matchSide.injective eq
  exact t.next hd hh

theorem along (k : J) : Along t.go (spine P) (t.idx k) (C k) ∧
    Along t.go (partner m) (t.idx k) (G k) := by
  constructor
  · intro e h
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp h
    exact ⟨_,t.face ⟨k,j⟩,⟨k,j⟩,rfl,rfl⟩
  intro e h
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp h
  let s := b.matchSide.symm ⟨k,j⟩
  have eq : b.matchSide s = ⟨k,j⟩ := Equiv.apply_symm_apply _ _
  refine ⟨_,?_,s,rfl,?_⟩
  · unfold partner; rw [t.mate,eq]
  rw [b.same,eq]; rfl


include t in
theorem apart (h : Clean (spine P) (partner m)) (s : Side C) :
    s.1 ≠ (b.matchSide s).1 := by
  intro eq
  apply h.loopless (t.key s).1
  rw [spine,partner,t.face,t.mate,eq]

include t in
theorem positions (h : Clean (spine P) (partner m))
    (hp : ∀ i, (P i).Simple) {s r : Side C}
    (he : s.1 = r.1) (hf : (b.matchSide s).1 = (b.matchSide r).1) : s = r := by
  have hk : (t.key s).1 = (t.key r).1 :=
    h.unique _ _ (by rw [spine,spine,t.face,t.face,he])
      (by rw [partner,partner,t.mate,t.mate,hf])
  have hs : (label P (t.key s).1).1 = t.x (label C s).1 :=
    (Prod.mk.inj (Prod.mk.inj (t.sides s)).1).1.symm
  have hr : (label P (t.key r).1).1 = t.x (label C r).1 :=
    (Prod.mk.inj (Prod.mk.inj (t.sides r)).1).1.symm
  rw [hk,hr] at hs
  obtain ⟨i,j⟩ := s
  obtain ⟨k,l⟩ := r
  change i = k at he
  subst k
  have hu : Function.Injective (fun u => t.x ((C i).corner u)) :=
    List.nodup_ofFn.mp (by rw [← Function.comp_def,← List.map_ofFn, Path.corner_list,
      ← Path.relabel_nodes,t.left]; exact hp _)
  change t.x ((C i).sides.get l).1 = t.x ((C i).sides.get j).1 at hs
  rw [← Path.endpoints,← Path.endpoints] at hs
  obtain rfl : l = j := Fin.castSucc_injective _ (hu hs)
  rfl

include t in
theorem unique (hin : Function.Injective w)
    (hp : ∀ d, 0 < w d) (hb : ∀ d, w d + w d < n)
    {s r : Side C} (he : Unordered (label C s) (label C r)) : s = r := by
  have aux (s : Side C) : t.go (t.key s).1 (label C s).1 (label C s).2 := ⟨_,rfl,rfl⟩
  have eq := t.inc (aux s)
  have er := t.inc (aux r)
  have less := hb (t.key s).1
  have less' := hb (t.key r).1
  rcases he with he|he
  · have hh := (advance _ eq less).1
    rw [he,(advance _ er less').1] at hh
    apply t.inj
    refine Prod.ext (hin hh.symm) ?_
    have h1 := (Prod.mk.inj (Prod.mk.inj (t.sides s)).1).2
    have h2 := (Prod.mk.inj (Prod.mk.inj (t.sides r)).1).2
    rw [← h1,← h2]; exact congrArg (fun e => t.y (Prod.fst e)) he
  rw [he] at eq
  change t.y (label C r).1 = t.y (label C r).2 + _ at eq
  rw [er,add_assoc,← Nat.cast_add] at eq
  have hz := congrArg Fin.val (add_left_cancel ((add_zero _).trans eq))
  change 0 = (w (t.key r).1 + w (t.key s).1) % n at hz
  rw [Nat.mod_eq_of_lt (by omega)] at hz
  have := hp (t.key s).1
  omega

theorem value (hb : ∀ d, w d + w d < n) (he : Equal m w) (k : J) :
    length t.y (C k) = ∑ j, w ⟨t.idx k,j⟩ ∧ length t.y (G k) = length t.y (C k) := by
  have hh (s : Side C) :
      dist t.y (label C s).1 (label C s).2 = w (t.key s).1 :=
    (advance t.y (t.inc (show t.go (t.key s).1 (label C s).1 (label C s).2
      from ⟨s,rfl,rfl⟩)) (hb _)).2
  have hl : length t.y (C k) = ∑ j, w ⟨t.idx k,j⟩ :=
    (sum_congr rfl (fun j _ => hh ⟨k,j⟩)).trans (t.colsum k)
  refine ⟨hl,?_⟩
  rw [hl,he,← t.graysum]
  apply sum_congr rfl
  intro j _
  have h := hh (b.matchSide.symm ⟨k,j⟩)
  rw [b.same,Equiv.apply_symm_apply] at h
  exact h

theorem endpoint (hb : ∀ d, w d + w d < n) (k : J) :
    t.y (C k).target = t.y (C k).source + ↑(length t.y (C k)) := by
  have help (p : Path U) (h : Forward t.go p) :
      t.y p.target = t.y p.source + ↑(length t.y p) := by
    induction p with
    | last a => rw [show length t.y (.last a) = 0 by simp [length,Path.sides],Nat.cast_zero,add_zero]; rfl
    | step a q ih =>
      obtain ⟨d,hd⟩ := h (a,q.source) List.mem_cons_self
      have he : t.y q.source = t.y a + ↑(w d) := t.inc hd
      rw [Path.target,Path.source,length_step,(advance _ he (hb d)).2,Nat.cast_add,
        ih (fun e hh => h e (List.mem_cons_of_mem _ hh)),he,add_assoc]
  exact help _ fun e he => by
    obtain ⟨d,_,hd⟩ := (t.along k).1 e he
    exact ⟨d,hd⟩

theorem cost_mark [Fintype I] (w : Side P → ℕ) (i : I) :
    cost w (mark (spine P) i) = ∑ j, w ⟨i,j⟩ := by
  rw [cost,Fintype.sum_sigma]
  rw [sum_eq_single i]
  · simp [mark,spine]
  · intro k _ hn; simp [mark,spine,hn]
  · simp

theorem either [Fintype I] (hp : ∀ i, (P i).Simple) (hq : ∀ i, (Q i).Simple)
    (hb : ∀ d, w d + w d < n) (ht : ∀ i, (∑ j, w ⟨i,j⟩) + (∑ j, w ⟨i,j⟩) < n)
    (he : Equal m w) (hx : Exact (spine P) (partner m) w) (pos : ∀ d, 0 < w d)
    (k : J) {r : Path U} (hr : AnyWay t.go r) (hs : (C k).source = r.source)
    (hf : (C k).target = r.target) (hl : length t.y r ≤ length t.y (C k)) :
    r = C k ∨ r = G k := by
  obtain ⟨hu,hv⟩ := t.single hp hq
  obtain ⟨h₁,h₂⟩ := t.value hb he k
  have inc : ∀ {d x z}, t.go d x z → t.y z = t.y x + ↑(w d) :=
    fun h => t.inc h
  exact short_walk (step := t.go) (w := w) (y := t.y) @inc hb pos hx hu hv
    (t.along k).1 (t.along k).2 (h₁.trans (cost_mark _ _).symm) h₂
    (by rw [h₁]; exact ht _) (t.endpoint hb k) (b.start k) hr hs hf hl

end Cover

open Sheets Mixed
variable [Fintype I] {A : Set (I × Fin n)}

theorem projected_side {K F : Type*} [Fintype K] {R T : K → Path F} (d : Pairing R T)
    (s : Side (readFaces R d.left)) :
    Prod.map d.project d.project (label (readFaces R d.left) s) =
      label R ((readSides R d.left).symm s) := by
  obtain ⟨r,rfl⟩ := (readSides R d.left).surjective s
  rw [read_label,Equiv.symm_apply_apply,foot_ordinary,tip_ordinary]
  exact Path.endpoints _ _

def make (m : Pairing P Q) (he : Equal m w)
    (ha : (liftPair (n := n) m w he).Closed A) :
    Cover m w n ((liftPair m w he).restrict A ha).lifted := by
  let t := w ∘ m.matchSide.symm
  let c := liftPair (n := n) m w he
  let d := c.restrict A ha
  let R := Mixed.family w A
  let T := Mixed.family t A
  let C := readFaces R d.left
  let G := readFaces T d.right
  let cut := Pairing.cutEquiv (lifted w) A
  let key (s : Side C) := slot w (cut ((readSides R d.left).symm s)).val
  refine ⟨fun k => k.val.1,Prod.fst ∘ d.project,Prod.snd ∘ d.project,key,?_,
    fun s => rfl,?_,?_,?_,?_,?_,?_⟩
  · intro s r e
    exact (readSides R d.left).symm.injective
      (cut.injective (Subtype.ext ((slot w).injective e)))
  · intro s
    rfl
  · intro k
    exact Mixed.projected d k
  · intro k
    rw [Simplify.compose,d.right_image]
    exact Sheets.image t k.val
  · intro k
    have hl : (C k).sides.length = (P k.val.1).sides.length :=
      (Path.slots (fun j => d.left ⟨k,j⟩)).trans (Mixed.length w k)
    exact Fintype.sum_equiv (finCongr hl) _ _ (fun _ => rfl)
  · intro k
    have hl : (G k).sides.length = (Q k.val.1).sides.length :=
      (Path.slots (fun j => d.right ⟨k,j⟩)).trans (Mixed.length t k)
    exact Fintype.sum_equiv (finCongr hl) _ _ (fun _ => rfl)
  intro s
  exact (projected_side d s).trans (Sheets.side w (cut ((readSides R d.left).symm s)).val)

end UniqueShortestPaths.Twist
