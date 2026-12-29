import Unlayered.Detours
namespace Unlayered.Product.Config
open Grid SimpleGraph Moves Finset
open scoped Classical
noncomputable section
variable (C : Config) {u v : C.Node} {A B : C.Record}

def links (L : C.Record) : ℕ :=
  (L.map (fun e => if ∀ x ∈ e, C.Core x then (0 : ℕ) else 1)).sum

theorem links_append (A B : C.Record) : C.links (A++B) = C.links A + C.links B := by
  simp [links]

theorem links_none (h : C.Internal u v A) : C.links A = 0 := by
  obtain ⟨o,_,_,ha,hc⟩ := h
  clear hc
  induction A with
  | nil => rfl
  | cons e L ih =>
    have he : ∀ x ∈ e, C.Core x := fun x hx => ⟨o,ha e List.mem_cons_self x hx⟩
    have hh := ih (fun f hf => ha f (List.mem_cons_of_mem e hf))
    simpa only [links,List.map_cons,List.sum_cons,ite_eq_left he,zero_add] using hh

theorem links_all (hm : 0 < C.m) (h : C.Across u v A) : C.links A = C.m+1 := by
  obtain ⟨a,i,_,_,_,ha,hl⟩ := h
  rw [← hl]
  have hh : ∀ e ∈ A, ¬ ∀ x ∈ e, C.Core x := by
    intro e he he'
    obtain ⟨k,hk⟩ := C.interior hm (show e ∈ C.chain a i by rw [← ha];exact List.mem_toFinset.mpr he)
    exact C.off_core (he' _ hk)
  clear ha hl
  induction A with
  | nil => rfl
  | cons e L ih =>
    have he := hh e List.mem_cons_self
    have ht := ih (fun f hf => hh f (List.mem_cons_of_mem e hf))
    simp only [links,List.map_cons,List.sum_cons,ite_eq_right he,List.length_cons]
    unfold links at ht; omega

def abscissa : C.Node → ℤ
  | .inl (o,_) => x o
  | .inr _ => 0

theorem fixed (h : C.Internal u v A) : C.abscissa u = C.abscissa v := by
  obtain ⟨_,⟨_,rfl⟩,⟨_,rfl⟩,_⟩ := h;rfl

theorem increasing (h : C.Across u v A) : C.abscissa u < C.abscissa v := by
  obtain ⟨a,i,hi,rfl,rfl,_⟩ := h
  change x (point C.ho a i) < x (point C.ho a (i+1))
  rw [(coords C.ho a hi.le).1,(coords C.ho a hi).1,Nat.cast_succ,add_mul]
  have hh := (C.ho.shape _ a.2.property).1
  have hu : 1 ≤ x a.1.val := by unfold x;omega
  have hs := a.1.property.1
  linarith

theorem forward_data (hm : 0 < C.m) (h : C.Forward u v A) :
    C.links A = C.m+1 ∧ C.abscissa u < C.abscissa v := by
  obtain ⟨_,_,_,rfl,h₁,h₂⟩ := h
  rw [links_append,C.links_none h₁,C.links_all hm h₂,zero_add,C.fixed h₁]
  exact ⟨rfl,C.increasing h₂⟩

theorem backward_data (hm : 0 < C.m) (h : C.Backward u v A) :
    C.links A = C.m+1 ∧ C.abscissa v < C.abscissa u := by
  obtain ⟨_,_,_,rfl,h₁,h₂⟩ := h
  rw [links_append,C.links_all hm h₁,C.links_none h₂,add_zero,← C.fixed h₂]
  exact ⟨rfl,C.increasing h₁⟩

theorem zig_data (hm : 0 < C.m) (h : C.Zigzag u v A) :
    C.links A = (C.m+1)+(C.m+1) := by
  obtain ⟨_,_,_,_,_,rfl,h₁,h₂,h₃⟩ := h
  rw [links_append,links_append,C.links_all hm h₁,C.links_none h₂,C.links_all hm h₃,zero_add]

theorem exclusive (hm : 0 < C.m) :
    (C.Internal u v A → ¬ C.Forward u v A ∧ ¬ C.Backward u v A ∧ ¬ C.Zigzag u v A) ∧
    (C.Forward u v A → ¬ C.Backward u v A ∧ ¬ C.Zigzag u v A) ∧
    (C.Backward u v A → ¬ C.Zigzag u v A) := by
  have hs := @C.links_none u v A
  have hf := @C.forward_data u v A hm
  have hb := @C.backward_data u v A hm
  have hz := @C.zig_data u v A hm
  grind

theorem stationary_iff (p : C.product.Walk u v) (h : IsMove C.Mark p) (hp : p.IsPath) :
    C.Internal u v p.edges ↔ ∃ o, C.Located o u ∧ C.Located o v := by
  constructor
  · rintro ⟨o,hu,hv,_⟩;exact ⟨o,hu,hv⟩
  rintro ⟨o,hu,hv⟩
  have he : C.abscissa u = C.abscissa v := by
    obtain ⟨_,rfl⟩ := hu;obtain ⟨_,rfl⟩ := hv;rfl
  rcases C.four p h hp with hi|⟨_,_,_,_,hl,hr⟩|⟨_,_,_,_,hl,hr⟩|hz
  · exact hi
  · exact False.elim (by linarith [C.fixed hl,C.increasing hr])
  · exact False.elim (by linarith [C.fixed hr,C.increasing hl])
  obtain ⟨_,_,_,_,_,_,⟨a,i,hi,rfl,rfl,_⟩,⟨o',hs,ht,_⟩,b,j,hj,rfl,rfl,_⟩ := hz
  have h₁ := (C.copy_unique hs (C.in_copy (C.loc a i) (C.output a))).symm.trans
    (C.copy_unique ht (C.in_copy (C.loc b j) (C.output b)))
  have h₂ := (C.copy_unique hu (C.in_copy (C.loc a (i+1)) (C.input a))).symm.trans
    (C.copy_unique hv (C.in_copy (C.loc b (j+1)) (C.input b)))
  obtain ⟨rfl,rfl⟩ := edge_unique C.ho hi hj (by
    change s(C.loc a i,C.loc a (i+1)) = s(C.loc b j,C.loc b (j+1));rw [h₁,h₂])
  exact False.elim (h.2.2.1.ne' (Walk.length_eq_zero_iff.mpr (Walk.isPath_iff_nil.mp hp)))
end
end Unlayered.Product.Config
