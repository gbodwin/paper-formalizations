import Geometry.Attach
open SimpleGraph Finset Final Amplification.Threshold
open scoped Classical
namespace Geometry
noncomputable section
variable {n s i j : ℕ}

def loss : ℕ := 2^24

lemma small (hs : 2 ≤ s) (sn : s ≤ n) (bound : n^i*s^j ≤ 84^2*n^11) :
    Supply n s i j loss := by
  have hn := hs.trans sn
  let x (a : ℕ) : Fin n := ⟨min a (n-1),by omega⟩
  have hx (a : ℕ) (ha : a ≤ n-1) : (x a).val = a := min_eq_left ha
  obtain ⟨p,hp⟩ := Bundle.chain (line n) x (n-1) (by
    intro a ha
    apply (fromRel_adj ..).mpr
    constructor
    · intro h
      have e := congrArg Fin.val h
      rw [hx _ ha.le,hx _ ha] at e
      omega
    · left
      rw [hx _ ha.le,hx _ ha])
  let f : Fin (n-1) ↪ Sym2 (Fin n) := {
    toFun := fun a => s(x a.val,x (a.val+1))
    inj' := by
      intro a b eq
      rcases Sym2.eq_iff.mp eq with ⟨e,h⟩|⟨e,h⟩
      · have t := congrArg Fin.val e
        change (x a.val).val = (x b.val).val at t
        rw [hx _ a.isLt.le,hx _ b.isLt.le] at t
        exact Fin.ext t
      · have t := congrArg Fin.val e
        have u := congrArg Fin.val h
        change (x a.val).val = (x (b.val+1)).val at t
        change (x (a.val+1)).val = (x b.val).val at u
        rw [hx _ a.isLt.le,hx _ b.isLt] at t
        rw [hx _ a.isLt,hx _ b.isLt.le] at u
        omega }
  refine ⟨Fin n,Fin (n-1),inferInstance,inferInstance,line n,{x 0,x (n-1)},f,
    (Fintype.card_fin _).le,(card_insert_le ..).trans (by simp;omega),?_,?_⟩
  · intro a
    refine ⟨x 0,by simp,x (n-1),by simp,⟨⟨fun v => v.val,1,by decide,{v | v.val ≤ a.val},
      by change (x 0).val ≤ a.val; rw [hx _ (by omega)]; omega,
      by change ¬ (x (n-1)).val ≤ a.val; rw [hx _ le_rfl]; omega,p,?_,?_,?_⟩⟩⟩
    · rw [hp,hx _ le_rfl,hx _ (by omega)]; simp
    · intro u v h
      have := ((fromRel_adj ..).mp h).2
      omega
    · intro u v _ delta hu hv
      change u.val ≤ a.val at hu
      change ¬v.val ≤ a.val at hv
      change s(u,v) = s(x a.val,x (a.val+1))
      have he : u = x a.val := Fin.ext (by rw [hx _ a.isLt.le]; omega)
      have he' : v = x (a.val+1) := Fin.ext (by rw [hx _ a.isLt]; omega)
      rw [he,he']
  · rw [Fintype.card_fin]
    have price : n^i*s^j ≤ (loss*(n-1))^11 := by
      apply bound.trans
      have l : 84^2 ≤ 84^11 := by decide
      exact (Nat.mul_le_mul_right _ l).trans (by
        rw [← mul_pow]
        apply Nat.pow_le_pow_left
        unfold loss; omega)
    exact_mod_cast price
end
end Geometry
