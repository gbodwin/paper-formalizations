prelude
import RoundedPaths
namespace Rounding
open JointCover Host Fabric
variable {A V E I : Type} {phys : E → V × V} {virt : A → V × V}
  {links : List A} {G : List E} {seeds : List I} {C L : Nat}
  {x y z : V} {l p : List E} {e : E}

theorem access (ht : Trail phys x y l) (he : e ∈ l) (hz : (phys e).1 = z ∨ (phys e).2 = z) :
    (∃ w, w.Sublist l ∧ Trail phys x z w) ∧ (∃ w, w.Sublist l ∧ Trail phys z y w) := by
  induction ht with
  | stay => contradiction
  | step a =>
    obtain rfl := List.mem_singleton.mp he
    rcases hz with rfl|rfl
    · exact ⟨⟨[],List.nil_sublist _,.stay _⟩,⟨_,.refl _,.step _⟩⟩
    · exact ⟨⟨_,.refl _,.step _⟩,⟨[],List.nil_sublist _,.stay _⟩⟩
  | flip _ ih =>
    obtain ⟨⟨u,hu,tu⟩,⟨v,hv,tv⟩⟩ := ih he
    exact ⟨⟨_,hv,.flip tv⟩,⟨_,hu,.flip tu⟩⟩
  | @join x a y p q tp tq ip iq =>
    rcases List.mem_append.mp he with h|h
    · obtain ⟨⟨_,hu,tu⟩,⟨_,hv,tv⟩⟩ := ip h
      exact ⟨⟨_,hu.trans (List.sublist_append_left _ _),tu⟩,
        ⟨_,hv.append (.refl _),.join tv tq⟩⟩
    · obtain ⟨⟨_,hu,tu⟩,⟨_,hv,tv⟩⟩ := iq h
      exact ⟨⟨_,(List.Sublist.refl p).append hu,.join tp tu⟩,
        ⟨_,hv.trans (List.sublist_append_right _ _),tv⟩⟩

def Extend (phys : E → V × V) (x y : V) (l : List E) :=
  ∀ z p, Trail phys z x p → p.Nodup →
    ∃ w, Trail phys z y w ∧ w.Nodup ∧ w ⊆ p++l ∧ w.length ≤ p.length+l.length

theorem add_edge (h : Trail phys x y [e]) (hz : (phys e).1 = y ∨ (phys e).2 = y) :
    Extend phys x y [e] := by
  intro z p tp nd
  by_cases he : e ∈ p
  · obtain ⟨_,hw,tw⟩ := (access tp he hz).1
    exact ⟨_,tw,hw.nodup nd,fun _ h => List.mem_append_left _ (hw.subset h),
      Nat.le_trans hw.length_le (Nat.le_add_right _ _)⟩
  · refine ⟨_,.join tp h,?_,fun _ h => h,by simp⟩
    rw [List.nodup_append]
    exact ⟨nd,by simp,fun a ha b hb h => he (List.mem_singleton.mp hb ▸ h ▸ ha)⟩

theorem chain {q : List E} (h : Extend phys x y p) (k : Extend phys y z q)
    (r : List E) (eq : ∀ e, e ∈ r ↔ e ∈ p ∨ e ∈ q) (len : r.length = p.length+q.length) :
    Extend phys x z r := by
  intro v l tl nd
  obtain ⟨_,ts,ns,ss,hs⟩ := h _ _ tl nd
  obtain ⟨_,tt,nt,st,ht⟩ := k _ _ ts ns
  refine ⟨_,tt,nt,?_,by omega⟩
  intro a ha
  rw [List.mem_append,eq]
  rcases List.mem_append.mp (st ha) with h|h
  · exact (List.mem_append.mp (ss h)).imp_right Or.inl
  · exact .inr (.inr h)

theorem extend (ht : Trail phys x y l) : Extend phys x y l ∧ Extend phys y x l := by
  induction ht with
  | stay =>
    have h : ∀ u, Extend phys u u [] := fun u z p tp nd =>
      ⟨_,tp,nd,fun _ h => List.mem_append_left _ h,Nat.le_refl _⟩
    exact ⟨h _,h _⟩
  | step a => exact ⟨add_edge (.step _) (.inr rfl),add_edge (.flip (.step _)) (.inl rfl)⟩
  | flip _ ih => exact ih.symm
  | join _ _ ip iq =>
    exact ⟨chain ip.1 iq.1 _ (fun _ => List.mem_append) List.length_append,
      chain iq.2 ip.2 _ (by simp [or_comm]) (by simp [Nat.add_comm])⟩

theorem trim (ht : Trail phys x y l) :
    ∃ w, Trail phys x y w ∧ w.Nodup ∧ w ⊆ l ∧ w.length ≤ l.length := by
  simpa using (extend ht).1 x [] (.stay _) .nil

variable [DecidableEq E]
theorem menu {plans : I → A → List E} (hs : 0 < seeds.length)
    (ok : ∀ i ∈ seeds, Embeds virt phys links G L C (plans i)) :
    ∃ paths, Options virt phys links G L C seeds paths ∧
      ∀ a ∈ links, ∀ i ∈ seeds, paths a i ⊆ plans i a := by
  classical
  have h (a : A) (i : I) : ∃ p, a ∈ links → i ∈ seeds →
      Connects phys G L (virt a) p ∧ p.Nodup ∧ p ⊆ plans i a := by
    by_cases h : a ∈ links ∧ i ∈ seeds
    · obtain ⟨ht,hl,hp⟩ := (ok i h.2).1 a h.1
      obtain ⟨p,tp,nd,hsub,hlen⟩ := trim ht
      exact ⟨p,fun _ _ => ⟨⟨tp,Nat.le_trans hlen hl,fun _ he => hp _ (hsub he)⟩,nd,hsub⟩⟩
    · exact ⟨[],fun ha hi => False.elim (h ⟨ha,hi⟩)⟩
  let paths := fun a i => Classical.choose (h a i)
  have pick := fun a i => Classical.choose_spec (h a i)
  refine ⟨paths,⟨hs,fun a ha i hi => (pick a i ha hi).1,
    fun a ha i hi => (pick a i ha hi).2.1,?_⟩,fun a ha i hi => (pick a i ha hi).2.2⟩
  intro e _
  rw [total,swapMass links seeds (fun a i => mass (paths a i) (hit e)),Nat.mul_comm,← mconst]
  apply mono
  intro i hi
  have hc := (ok i hi).2 e
  rw [mjoin] at hc
  apply Nat.le_trans _ hc
  apply mono
  intro a ha
  by_cases he : e ∈ paths a i
  · have hl := summand ((pick a i ha hi).2.2 he) (hit e)
    exact Nat.le_trans (oneHit (pick a i ha hi).2.1 e) (by simpa [hit] using hl)
  · rw [no_hit he]; exact Nat.zero_le _
end Rounding
