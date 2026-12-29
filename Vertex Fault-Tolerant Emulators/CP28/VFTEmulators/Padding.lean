import Mathlib.Data.Finset.Sym
import VFTEmulators.ThreeLower

namespace VFTEmulators
open Finset
open scoped ENNReal
noncomputable section

variable {V U : Type*} [DecidableEq U] {G : Graph V} {H : Graph U}
  {i : V → U} {x y : V} {a b : U} {F : Finset V} {c : ℝ≥0∞}

def pad (i : V → U) (G : Graph V) : Graph U := G.image (Sym2.map i)

theorem pad_adj (hi : Function.Injective i) (h : Adj G x y) : Adj (pad i G) (i x) (i y) :=
  ⟨hi.ne h.1,mem_image.mpr ⟨_,h.2,rfl⟩⟩

theorem unpad_adj (hi : Function.Injective i) (h : Adj (pad i G) (i x) b) :
    ∃ y, b = i y ∧ Adj G x y := by
  obtain ⟨e,he,eq⟩ := mem_image.mp h.2
  induction e using Sym2.ind with
  | _ u v =>
    rw [Sym2.map_mk,Sym2.eq_iff] at eq
    rcases eq with ⟨hu,hv⟩ | ⟨hu,hv⟩
    · obtain rfl := hi hu
      exact ⟨v,hv.symm,fun ne => h.1 ((congrArg i ne).trans hv),he⟩
    · obtain rfl := hi hv
      exact ⟨u,hu.symm,fun ne => h.1 ((congrArg i ne).trans hu),Sym2.eq_swap ▸ he⟩

theorem recover_input (hi : Function.Injective i)
    (p : Route (pad i G) unitW (F.image i) a b c) (start : a = i x) :
    ∃ y, b = i y ∧ Route G unitW F x y c := by
  induction p generalizing x with
  | nil h =>
    exact ⟨_,start,.nil (fun e => h (mem_image.mpr ⟨_,e,start.symm⟩))⟩
  | @cons u v z d hu e _ ih =>
    subst u
    obtain ⟨v',hv,hv'⟩ := unpad_adj hi e
    obtain ⟨y',hy',q⟩ := ih hv
    exact ⟨y',hy',.cons (fun h => hu (mem_image_of_mem _ h)) hv' q⟩

theorem recover_leg (hi : Function.Injective i)
    (h : dist (pad i G) unitW (F.image i) (i x) b < ∞) :
    ∃ y, b = i y ∧ dist G unitW F x y ≤ dist (pad i G) unitW (F.image i) (i x) b := by
  obtain ⟨n,eq,p⟩ := attained (fun _ _ _ => unit_nat) h
  obtain ⟨y,hy,q⟩ := recover_input hi p rfl
  exact ⟨_,hy,(dist_le q).trans_eq eq.symm⟩

variable [Fintype V]
def restrictTo (i : V → U) (H : Graph U) : Graph V :=
  univ.filter fun e => Sym2.map i e ∈ H

theorem restrict_card (hi : Function.Injective i) (H : Graph U) :
    (restrictTo i H).card ≤ H.card := by
  rw [← card_image_of_injective _ (Sym2.map.injective hi)]
  apply card_le_card
  intro e he
  obtain ⟨j,hj,rfl⟩ := mem_image.mp he
  rw [restrictTo,mem_filter] at hj
  exact hj.2

theorem recover_route (hi : Function.Injective i)
    (p : Route H (dist (pad i G) unitW (F.image i)) (F.image i) a b c)
    (start : a = i x) (stop : b = i y) (fin : c < ∞) :
    cost G (restrictTo i H) unitW F x y ≤ c := by
  induction p generalizing x with
  | @nil u hu =>
    have eq := hi (start.symm.trans stop)
    subst y
    exact (self _ _ (show x ∉ F from fun e => hu (mem_image.mpr ⟨_,e,start.symm⟩))).le
  | @cons u v z d hu e q ih =>
    subst u
    obtain ⟨ha,hb⟩ := ENNReal.add_lt_top.mp fin
    obtain ⟨v',rfl,hd⟩ := recover_leg hi ha
    have h : Adj (restrictTo i H) x v' :=
      ⟨fun eq => e.1 (congrArg i eq),by simp [restrictTo,e.2]⟩
    have hx : x ∉ F := fun hm => hu (mem_image_of_mem _ hm)
    have hv : v' ∉ F := fun hm => q.start (mem_image_of_mem _ hm)
    exact (tri _ _ _ x v' y).trans
      (add_le_add ((edge _ hx hv h).trans hd) (ih rfl stop hb))

theorem padding {f t : ℕ} (hi : Function.Injective i) (ht : 0 < t)
    (h : Emulator (pad i G) H unitW f t) :
    Emulator G (restrictTo i H) unitW f t := by
  apply of_edges ht
  intro F hF x y hx hy e
  have hu : i x ∉ F.image i := by simp [hi.eq_iff,hx]
  have hv : i y ∉ F.image i := by simp [hi.eq_iff,hy]
  have d := (h (F.image i) (card_image_le.trans hF) _ _ hu hv).2
  have hs := d.trans (mul_le_mul' le_rfl (edge unitW hu hv (pad_adj hi e)))
  have hf : cost (pad i G) H unitW (F.image i) (i x) (i y) < ∞ :=
    lt_of_le_of_lt hs (by simp [unitW])
  obtain ⟨n,eq,p⟩ := attained (fun _ _ _ => repriced_nat) hf
  exact (recover_route hi p rfl rfl (lt_top_iff_ne_top.mpr (ENNReal.natCast_ne_top _))).trans
    (eq.ge.trans hs)

end
end VFTEmulators
