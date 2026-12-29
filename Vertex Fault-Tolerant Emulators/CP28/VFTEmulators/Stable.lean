import VFTEmulators.Slots
import VFTEmulators.Partition

namespace VFTEmulators
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V] {b k : ℕ} {h g : List (Sym2 V)}
  {x y : V} {e : Sym2 V} {word : List (Fin b)} {q : Slot V b k}

omit [DecidableEq V] in
theorem orientation_left (a : Sym2 V) : (orientation a).1 ∈ a := by
  have h : (orientation a).1 ∈ s((orientation a).1,(orientation a).2) := by simp
  rw [orient_eq] at h
  exact h

omit [DecidableEq V] in
theorem orientation_right (a : Sym2 V) : (orientation a).2 ∈ a := by
  have h : (orientation a).2 ∈ s((orientation a).1,(orientation a).2) := by simp
  rw [orient_eq] at h
  exact h

theorem incident_mem (m : e ∈ h) (v : x ∈ e) : e ∈ incidentList h x :=
  List.mem_filter.mpr ⟨m,decide_eq_true v⟩

theorem bucket_stable (pre : h <+: g) (m : e ∈ h) (v : x ∈ e) :
    bucket b g x e = bucket b h x e := by
  obtain ⟨t,rfl⟩ := pre
  unfold bucket
  have inc := incident_mem m v
  unfold incidentList at inc
  rw [List.filter_append,List.idxOf_append_of_mem inc]

def nextVertex (x : V) (e : Sym2 V) :=
  if x = (orientation e).1 then (orientation e).2 else (orientation e).1

theorem next_mem (x : V) (e : Sym2 V) : nextVertex x e ∈ e := by
  unfold nextVertex
  split
  · exact orientation_right _
  exact orientation_left _

theorem visit_step (h : List (Sym2 V)) (x : V) (e : Sym2 V) (i : Fin b)
    (is : List (Fin b)) :
    visit h b x e (i :: is) =
      (incidentList h x)[bucket b h x e*b + i.val]?.bind
        (fun a => visit h b (nextVertex x a) a is) := rfl

theorem visit_stable (pre : h <+: g) (m : e ∈ h) (v : x ∈ e)
    (ok : visit h b x e word = some y) : visit g b x e word = some y := by
  induction word generalizing x e with
  | nil => exact ok
  | cons i is ih =>
    rw [visit_step] at ok ⊢
    rw [bucket_stable pre m v]
    cases he : (incidentList h x)[bucket b h x e*b + i.val]? with
    | none => simp [he] at ok
    | some a =>
      have le := (List.getElem?_eq_some_iff.mp he).choose
      have eq : (incidentList g x)[bucket b h x e*b + i.val]? = some a := by
        have p : incidentList h x <+: incidentList g x := pre.filter _
        obtain ⟨t,et⟩ := p
        rw [← et,List.getElem?_append_left le,he]
      rw [eq]
      rw [he] at ok
      exact ih (List.mem_filter.mp (List.mem_of_getElem? he)).1 (next_mem _ _) ok

def directed (e : Sym2 V) (dir : Bool) :=
  if dir then orientation e else (orientation e).swap

theorem read_eq (m : q.1 ∈ h) :
    readSlot h q =
      (visit h b (directed q.1 q.2.1).2 q.1
        ((List.ofFn q.2.2.2).take q.2.2.1.val)).map
        (Prod.mk (directed q.1 q.2.1).1) := by
  simp [readSlot,m,directed]
  cases visit h b (if q.2.1 = true then orientation q.1 else (orientation q.1).swap).2 q.1
    ((List.ofFn q.2.2.2).take q.2.2.1.val) <;> rfl

theorem read_stable {p : V × V} (pre : h <+: g) (m : q.1 ∈ h)
    (hread : readSlot h q = some p) : readSlot g q = some p := by
  rw [read_eq m,Option.map_eq_some_iff] at hread
  obtain ⟨v,ok,rfl⟩ := hread
  have mem : (directed q.1 q.2.1).2 ∈ q.1 := by
    unfold directed
    split
    · exact orientation_right _
    exact orientation_left _
  rw [read_eq (pre.subset m),visit_stable pre m mem ok]
  rfl

theorem bill_stable (pre : h <+: g) (m : q ∈ issued b k h) :
    bill g q = bill h q := by
  classical
  obtain ⟨_,l,sub,ok⟩ := mem_filter.mp m
  obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp ok
  have ml : q.1 ∈ l := by
    by_contra ne
    simp [readSlot,ne] at hp
  unfold bill
  rw [read_stable (sub.trans pre) ml hp,read_stable sub ml hp]

variable [Fintype V] {G : Graph V} {w : Weight V} {f t T : ℕ} {s : Ledger V}

theorem charges_exact (record : Recorded G w f t T (localCharges b k) s) (p : V × V) :
    s.2 p = ((issued b k s.1).filter fun q => bill s.1 q = p).card := by
  induction record with
  | start => simp [issued]
  | @add h e _ _ ih =>
    let A := issued b k h.1
    let D := issued b k (h.1 ++ [e])
    let hit := fun q : Slot V b k => bill (h.1 ++ [e]) q = p
    have sub : A ⊆ D := issued_mono (List.prefix_append ..)
    have eq : (A.filter fun q => bill h.1 q = p) = A.filter hit := by
      apply filter_congr
      intro q hq
      unfold hit
      rw [bill_stable (List.prefix_append ..) hq]
    have part : D.filter hit \ A.filter hit = (D \ A).filter hit := by
      ext q
      simp only [mem_sdiff,mem_filter]
      tauto
    simp only [book,Pi.add_apply,localCharges,ih]
    rw [eq,add_comm,← part]
    exact card_sdiff_add_card_eq_card (filter_subset_filter _ sub)

end
end VFTEmulators
