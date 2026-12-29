import Outgoing

namespace DynamicSpanners.Outgoing
open Finset
abbrev Vtx (d : ℕ) := Fin (2*d+2)
def u (d : ℕ) : Vtx d := ⟨2*d,by omega⟩
def v (d : ℕ) : Vtx d := ⟨2*d+1,by omega⟩
def side {d : ℕ} (x : Vtx d) := x.val < d ∨ x = u d

def star (d : ℕ) : Graph (Vtx d) :=
  (univ ×ˢ univ).filter fun e =>
    (e.1.val < d ∧ e.2 = u d) ∨
    (d ≤ e.1.val ∧ e.1.val < 2*d ∧ e.2 = v d) ∨
    (e.1 = u d ∧ e.2 = v d)

theorem rule {d : ℕ} {x y : Vtx d} : (x,y) ∈ star d ↔
    (x.val < d ∧ y = u d) ∨ (d ≤ x.val ∧ x.val < 2*d ∧ y = v d) ∨
    (x = u d ∧ y = v d) := by simp [star]

theorem separates {d : ℕ} {x y : Vtx d} (h : (x,y) ∈ star d)
    (n : (x,y) ≠ (u d,v d)) : side x ↔ side y := by
  rw [rule] at h
  simp only [side,Ne,Prod.mk.injEq,Fin.ext_iff,u,v] at *
  omega

theorem no_bridge (d : ℕ) : ¬ Adj (B d (star d)) (u d) (v d) := by
  let a : Fin d → Vtx d := fun i => ⟨i.val,by omega⟩
  let b : Fin d → Vtx d := fun i => ⟨d+i.val,by omega⟩
  have size (f : Fin d → Vtx d) (h : Function.Injective f) : (univ.image f).card = d := by
    rw [card_image_of_injective _ h,card_univ,Fintype.card_fin]
  refine fun m => m.elim (fun h => exclude (L:=univ.image a) ?_ (size a ?_) ?_ (mem_rows.mp h))
    (fun h => exclude (L:=univ.image b) ?_ (size b ?_) ?_ (mem_rows.mp h))
  · intro x z
    obtain ⟨i,_,rfl⟩ := mem_image.mp z
    exact mem_nbr.mpr (.inr (rule.mpr (.inl ⟨i.isLt,rfl⟩)))
  · intro i j h
    exact Fin.ext (congrArg (fun x : Vtx d => x.val) h)
  · intro x z
    obtain ⟨i,_,rfl⟩ := mem_image.mp z
    change i.val < 2*d+1
    omega
  · intro x z
    obtain ⟨i,_,rfl⟩ := mem_image.mp z
    exact mem_nbr.mpr (.inr (rule.mpr (.inr (.inl ⟨Nat.le_add_right ..,by change d+i.val < 2*d;omega,rfl⟩))))
  · intro i j h
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
  · intro x z
    obtain ⟨i,_,rfl⟩ := mem_image.mp z
    change d+i.val < 2*d
    omega

theorem miss {d : ℕ} {S : Finset (Vtx d)} (m : v d ∉ S) :
    (u d,v d) ∉ emit (star d) S := by
  intro h
  obtain ⟨_,x,hx⟩ := emitted h
  obtain ⟨a,b⟩ := mem_inter.mp (first_sub _ _ hx)
  have f := rule.mp (mem_filter.mp a).2
  have g : x = v d := by
    simp only [Fin.ext_iff,u] at f ⊢
    omega
  exact m (g ▸ b)

theorem disconnected {d : ℕ} {S : Finset (Vtx d)} (m : v d ∉ S) (k : ℕ) :
    ¬ Within (emit (star d) S ∪ B d (star d)) k (u d) (v d) := by
  let H := emit (star d) S ∪ B d (star d)
  have stay {x y : Vtx d} (h : (x,y) ∈ H) : side x ↔ side y := by
    rcases mem_union.mp h with r|r
    · exact separates (emitted r).1 (fun eq => miss m (eq ▸ r))
    have a := B_sub d (star d) (.inl r)
    have bad := no_bridge d
    rcases a with z|z
    · exact separates z (fun eq => bad (.inl (eq ▸ r)))
    · exact (separates z (fun eq => bad (.inr ((show (x,y)=(v d,u d) from congrArg Prod.swap eq) ▸ r)))).symm
  have keep {x y : Vtx d} {t : ℕ} (p : Walk H x y t) : side x ↔ side y := by
    induction p with
    | nil => exact Iff.rfl
    | step e _ ih => exact (e.elim stay (fun g => (stay g).symm)).trans ih
  rintro ⟨_,_,w⟩
  have : side (v d) := (keep w).mp (.inr rfl)
  simp only [side,v,u,Fin.ext_iff] at this
  omega

theorem obstruction (d : ℕ) (S : Finset (Vtx d)) (m : v d ∉ S) :
    Fintype.card (Vtx d) = 2*d+2 ∧
    (∀ x y, (x,y) ∈ star d → (y,x) ∉ star d) ∧
    (u d,v d) ∈ star d ∧ ¬Adj (B d (star d)) (u d) (v d) ∧
    ∀ k, ¬Within (emit (star d) S ∪ B d (star d)) k (u d) (v d) := by
  refine ⟨Fintype.card_fin _,?_,rule.mpr (.inr (.inr ⟨rfl,rfl⟩)),no_bridge d,disconnected m⟩
  intro x y h g
  simp only [rule,Fin.ext_iff,u,v] at h g
  omega
end DynamicSpanners.Outgoing
