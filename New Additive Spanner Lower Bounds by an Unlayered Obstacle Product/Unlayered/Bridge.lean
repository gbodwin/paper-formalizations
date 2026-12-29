import Unlayered.Routes
import Unlayered.Moves

namespace Unlayered.Product.Config
open Grid SimpleGraph Finset Moves
open scoped Classical
noncomputable section
variable (C : Config) {a : C.Demand} {i : ℕ} {u v w : C.Node}

def Located (o : C.O) (u : C.Node) := ∃ s, u = C.inside o s
def Core (u : C.Node) := ∃ o, C.Located o u
def Mark (u : C.Node) := ∃ o s, u = C.inside o s ∧ Start C.ri s

theorem in_copy (o : C.O) (s : C.I) : C.Located o (C.inside o s) := ⟨s,rfl⟩
theorem mark_core (h : C.Mark u) : C.Core u := by
  obtain ⟨o,s,rfl,_⟩ := h;exact ⟨o,C.in_copy o s⟩
theorem port_mark (a : C.Demand) (i : ℕ) : C.Mark (C.port a i) :=
  ⟨_,_,rfl,(C.label a).1.property⟩
theorem copy_unique {o o' : C.O} (h : C.Located o u) (h' : C.Located o' u) : o = o' := by
  obtain ⟨s,rfl⟩ := h
  obtain ⟨t,ht⟩ := h'
  exact (Prod.mk.inj (Sum.inl.inj ht)).1

theorem off_core {o : C.O} {d : ↥C.outer} {k : Fin C.m} :
    ¬ C.Core (.inr ((o,d),k)) := by
  rintro ⟨_,_,h⟩; cases h

theorem next_link (hi : i < len C.ho a) (h : s(u,v) ∈ C.chain a i)
    (hv : ¬ C.Core v) (e : C.product.Adj v w) : s(v,w) ∈ C.chain a i := by
  have hm : s(v,w) ∈ edges C.product := by rw [edges,mem_edgeFinset,mem_edgeSet];exact e
  rw [C.partition] at hm
  obtain ⟨b,_,hb⟩ := mem_biUnion.mp hm
  obtain ⟨j,hj,hb⟩ := mem_biUnion.mp hb
  rcases mem_union.mp hb with hb|hb
  · obtain ⟨l,_,he⟩ := mem_image.mp hb
    rcases Sym2.eq_iff.mp he with ⟨h₁,_⟩|⟨_,h₁⟩
    · exact (hv ⟨_,_,h₁.symm⟩).elim
    · exact (hv ⟨_,_,h₁.symm⟩).elim
  · rcases v with ⟨o,s⟩|⟨⟨o,d⟩,k⟩
    · exact (hv ⟨o,s,rfl⟩).elim
    obtain ⟨h₁,h₂⟩ := C.named h (Sym2.mem_mk_right ..)
    obtain ⟨h₃,h₄⟩ := C.named hb (Sym2.mem_mk_left ..)
    obtain ⟨rfl,rfl⟩ := C.recover hi (mem_range.mp hj) (h₁.symm.trans h₃)
      (congrArg C.plug (h₂.symm.trans h₄))
    exact hb

theorem follow (hi : i < len C.ho a) (p : C.product.Walk v w)
    (h : s(u,v) ∈ C.chain a i) (hp : ∀ x ∈ p.support.dropLast, ¬ C.Core x) :
    ∀ e ∈ p.edges, e ∈ C.chain a i := by
  induction p generalizing u with
  | nil => simp
  | cons e p ih =>
    rw [Walk.support_cons,List.dropLast_cons_of_ne_nil p.support_ne_nil] at hp
    have hs := C.next_link hi h (hp _ List.mem_cons_self) e
    rw [Walk.edges_cons]
    intro f hf
    rcases List.mem_cons.mp hf with rfl|hf
    · exact hs
    · exact ih hs (fun x hx => hp x (List.mem_cons_of_mem _ hx)) _ hf

theorem end_of_link (h : s(u,v) ∈ C.chain a i) (hu : C.Core u) :
    u = C.stop a i ∨ u = C.port a (i+1) := by
  have aux (j : ℕ) (h : C.slot a i j = u) : u = C.stop a i ∨ u = C.port a (i+1) := by
    cases j with
    | zero => exact .inl h.symm
    | succ j =>
      rw [slot] at h
      split at h
      · exact (C.off_core (h.symm ▸ hu)).elim
      · exact .inr h.symm
  obtain ⟨j,_,h⟩ := mem_image.mp h
  rcases Sym2.eq_iff.mp h with ⟨h₁,_⟩|⟨_,h₁⟩
  · exact aux _ h₁
  · exact aux _ h₁

def position (a : C.Demand) (i : ℕ) : C.Node → ℕ
  | .inl z => if Sum.inl z = C.port a (i+1) then C.m+1 else 0
  | .inr (_,k) => k.val+1

theorem end_pos (hi : i < len C.ho a) :
    C.position a i (C.stop a i) = 0 ∧ C.position a i (C.port a (i+1)) = C.m+1 := by
  have h : C.stop a i ≠ C.port a (i+1) := fun he => C.loc_ne hi (Prod.mk.inj (Sum.inl.inj he)).1
  exact ⟨ite_eq_right h,ite_eq_left rfl⟩

theorem progress (hi : i < len C.ho a) {j : ℕ} (hj : j ≤ C.m+1) :
    C.position a i (C.slot a i j) = j := by
  cases j with
  | zero => exact (C.end_pos hi).1
  | succ j =>
    rw [slot]
    split
    · rfl
    · have he : j = C.m := by omega
      rw [(C.end_pos hi).2,he]

theorem bound (hi : i < len C.ho a) (p : C.product.Walk u v)
    (hp : ∀ e ∈ p.edges, e ∈ C.chain a i) :
    C.position a i v ≤ C.position a i u + p.length ∧
    C.position a i u ≤ C.position a i v + p.length := by
  induction p with
  | nil => simp
  | @cons x y z e p ih =>
    rw [Walk.edges_cons] at hp
    have hh := ih (fun f hf => hp _ (List.mem_cons_of_mem _ hf))
    obtain ⟨j,hj,he⟩ := mem_image.mp (hp _ List.mem_cons_self)
    have hj' := mem_range.mp hj
    have h₁ := C.progress hi hj'.le
    have h₂ := C.progress hi (show j+1 ≤ C.m+1 from hj')
    rw [Walk.length_cons]
    rcases Sym2.eq_iff.mp he with ⟨h,h'⟩|⟨h,h'⟩ <;> rw [h] at h₁ <;> rw [h'] at h₂ <;> omega

end
end Unlayered.Product.Config
