prelude
import Front39
namespace Cheapest39
open JointCover Fabric
variable {U E : Type} [DecidableEq U] {x y z : U} {phys : E → U × U} {w : E → Nat}
  {G p q : List E} {L : Nat}

theorem extend {r : Row U E} (h : (x,p) ∈ r) {e : E} (he : e ∈ G) (ha : Adj phys e x y)
    (w : E → Nat) (z : U) :
    ∃ q, (y,q) ∈ step phys G w z r ∧ mass q w ≤ mass p w + w e := by
  obtain ⟨q,hq,hc⟩ := cheapest w h
  refine ⟨q++[e],List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨e,he,?_⟩),?_⟩
  · rcases ha with ha|ha <;> rw [ha]
    · exact List.mem_append_left _ (by simp [proposal,hq])
    · exact List.mem_append_right _ (by simp [proposal,hq])
  · simpa [appMass] using Nat.add_le_add_right hc (w e)

def Further (phys : E → U × U) (G : List E) (w : E → Nat) (z x y : U) (p : List E) :=
  ∀ i q, (x,q) ∈ table phys G w z i →
    ∃ r, (y,r) ∈ table phys G w z (i+p.length) ∧ mass r w ≤ mass q w + mass p w

theorem more (ht : Trail phys x y p) (hs : p ⊆ G) (z : U) (w : E → Nat) :
    Further phys G w z x y p ∧ Further phys G w z y x p := by
  induction ht with
  | stay => constructor <;> intro i q h <;> exact ⟨q,h,Nat.le_refl _⟩
  | step e =>
    have he := hs (List.mem_singleton_self e)
    constructor <;> intro i q h
    · simpa [table] using extend h he (.inl rfl : Adj phys e _ _) w z
    · simpa [table] using extend h he (.inr rfl : Adj phys e _ _) w z
  | flip _ ih => exact (ih hs).symm
  | @join a b c l r _ _ il ir =>
    obtain ⟨f,g⟩ := il fun _ hm => hs (List.mem_append_left _ hm)
    obtain ⟨j,k⟩ := ir fun _ hm => hs (List.mem_append_right _ hm)
    constructor
    · intro i q h
      obtain ⟨u,hu,le⟩ := f i q h
      obtain ⟨v,hv,lv⟩ := j _ u hu
      exact ⟨v,by rw [List.length_append,← Nat.add_assoc];exact hv,by rw [appMass];omega⟩
    · intro i q h
      obtain ⟨u,hu,le⟩ := k i q h
      obtain ⟨v,hv,lv⟩ := g _ u hu
      exact ⟨v,by rw [List.length_append,Nat.add_comm l.length,← Nat.add_assoc];exact hv,
        by rw [appMass];omega⟩

def path (phys : E → U × U) (G : List E) (L : Nat) (w : E → Nat) (a : U × U) :=
  (best w a.2 (table phys G w a.1 L)).getD []

theorem optimum {a : U × U} (h : Connects phys G L a p) (w : E → Nat) :
    Connects phys G L a (path phys G L w a) ∧ mass (path phys G L w a) w ≤ mass p w := by
  have hz (i : Nat) : (a.1,([] : List E)) ∈ table phys G w a.1 i := by
    cases i <;> simp [table,step]
  obtain ⟨q,hq,hc⟩ := (more h.1 (fun _ => h.2.2 _) a.1 w).1 _ _ (hz (L-p.length))
  rw [Nat.sub_add_cancel h.2.1] at hq
  obtain ⟨r,hr,le⟩ := cheapest w hq
  rw [path,hr]
  exact ⟨sound phys G w _ _ _ (select hr),Nat.le_trans le (by simpa using hc)⟩

omit [DecidableEq U] in
theorem full [DecidableEq E] (hn : q.Nodup) (hs : q ⊆ p) (hl : p.length ≤ q.length) : p.Nodup := by
  induction p generalizing q with
  | nil => simp
  | cons e p ih =>
    have he : e ∈ q := by
      apply Classical.byContradiction
      intro no
      have h : q ⊆ p := fun _ ha => (List.mem_cons.mp (hs ha)).resolve_left (fun eq => no (eq ▸ ha))
      have := hn.length_le_of_subset h
      simp at hl;omega
    have hw := (List.perm_cons_erase he).nodup_iff.mp hn
    have hh : q.erase e ⊆ p := by
      intro a ha
      rcases List.mem_cons.mp (hs (List.erase_subset ha)) with eq|hm
      · exact False.elim ((List.nodup_cons.mp hw).1 (eq ▸ ha))
      · exact hm
    have len := (List.perm_cons_erase he).length_eq
    refine List.nodup_cons.mpr ⟨?_,ih (List.nodup_cons.mp hw).2 hh (by simp at hl len;omega)⟩
    intro hem
    have hh' : q ⊆ p := fun _ ha => (List.mem_cons.mp (hs ha)).elim (fun eq => eq.symm ▸ hem) id
    have := hn.length_le_of_subset hh'
    simp at hl;omega

theorem clean [DecidableEq E] {a : U × U} (h : AtMost phys G L a)
    (hw : ∀ e, 0 < w e) : (path phys G L w a).Nodup := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨ht,hl,hs⟩ := (optimum hp w).1
  obtain ⟨q,tq,nq,sq,lq⟩ := Rounding.trim ht
  have hq : Connects phys G L a q := ⟨tq,Nat.le_trans lq hl,fun _ he => hs _ (sq he)⟩
  have cmp := (optimum hq w).2
  let z := fun e => w e - 1
  have low := charge (fun _ he => sq he) (oneHit nq) z
  have eq (p : List E) : mass p w = mass p z + p.length := by
    have hx : w = fun e => z e + 1 := by funext e;unfold z;have := hw e;omega
    conv => lhs; rw [hx,mplus,mconst,Nat.mul_one]
  rw [eq,eq q] at cmp
  rw [Nat.mul_one] at low
  exact full nq sq (by omega)
end Cheapest39
