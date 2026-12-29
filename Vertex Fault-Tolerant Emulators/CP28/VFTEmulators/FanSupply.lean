import VFTEmulators.FanGreedy
namespace VFTEmulators.Gadget
open Finset N FilterFan
open scoped Classical ENNReal
noncomputable section
variable {m p : ℕ} (J : Net m) (R : Finset (Coin (N m p)))

theorem supply (m p h : ℕ) (room : 2*(h+1)^5 < m) :
    ∃ J : Net m, Far J p ∧ Cap J h ∧ m*h ≤ 2*J.card := by
  let pool := univ.filter fun J : Net m => Far J p ∧ Cap J h
  have init : ∅ ∈ pool := by simp [pool,Far,Cap]
  obtain ⟨J,hj,great⟩ := exists_max_image pool card ⟨_,init⟩
  obtain ⟨far,cap⟩ := (mem_filter.mp hj).2
  refine ⟨J,far,cap,?_⟩
  by_contra! few
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (slack J Prod.fst h).card by
    have := many J few Prod.fst;omega)
  have ex : ∃ j ∈ slack J Prod.snd h, y j ∉ ball J (a (p := p) i) 5 := by
    by_contra! sub
    have sz := (card_le_card_of_injOn y (s := slack J Prod.snd h)
      (t := ball J (a (p := p) i) 5) sub (fun _ _ _ _ => N.y.inj)).trans (boundBall J cap ..)
    have := many J few Prod.snd
    omega
  obtain ⟨j,hj2,out⟩ := ex
  have diff : 5 < len (K J p) (a i) (y j) := by
    by_contra! low
    obtain ⟨n,eq,path⟩ := attained (fun _ _ _ => unit_nat) (low.trans_lt (by norm_num))
    exact out (close J (b := a i) trivial path 5 (by rw [← eq];norm_num;exact low))
  have miss : (i,j) ∉ J := fun e =>
    diff.not_ge ((edge unitW (notMem_empty _) (notMem_empty _) (Kedge J e)).trans
      (by change (1 : ℝ≥0∞) ≤ 5;norm_num))
  have bigger := great (insert (i,j) J) (mem_filter.mpr ⟨mem_univ _,adjoin J far i j diff,
    addCap J Prod.fst cap.1 _ hi,addCap J Prod.snd cap.2 _ hj2⟩)
  rw [card_insert_of_notMem miss] at bigger;omega

end
end VFTEmulators.Gadget
