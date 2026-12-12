import OnlineReachabilityPreservers.FountainUnion

/-! All source and destination pairs qualify. The original positions
of the destinations are consecutive, beginning at index two. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Fountain
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {m q L : ℕ} (f : Fin q → List (Fin q))

theorem point_inj (m q : ℕ) : Function.Injective (point (m := m) q) :=
  (labels m q).injective.comp Sum.inl_injective

theorem lift {j : I m} {a b} (h : Before rows j a b) :
    Before (family m f) (name q j) (point q a) (point q b) := by
  simpa only [SourceAudit.BeforeIn,original] using
    listBefore_map (point q) ((valid j).2.map (point_inj m q)) h

theorem target (i j : Fin m) :
    Ravel.Target (family m f) (name q P) (point q (.inl (x i))) (point q (.inl (t j))) := by
  let z (a : Fin (2*m+4)) := point q (.inl a)
  have main {a b : Fin (2*m+4)} (lt : a.val < b.val) :
      Before (family m f) (name q P) (z a) (z b) :=
    lift f (main_order.mpr ⟨a,b,rfl,rfl,lt⟩)
  have row (u : Fin m) (d : Fin 8) :
      Before (family m f) (name q (leg u d)) (point q (tail u d)) (point q (tip u d)) :=
    lift f (step.mpr ⟨rfl,rfl⟩)
  have off (u : Fin m) (d : Fin 8) := (earlier q u d).ne'
  have vy : Before (family m f) (name q P) (z v) (z y) := main (by simp [v,y])
  have vx : Before (family m f) (name q P) (z v) (z (x i)) := main (by simp [v,x])
  have yx : Before (family m f) (name q P) (z y) (z (x i)) := main (by simp [y,x]; omega)
  have yw : Before (family m f) (name q P) (z y) (z w) := main (by simp [y,w])
  have wx : Before (family m f) (name q P) (z w) (z (x i)) := main (by simp [w,x])
  have ty : Before (family m f) (name q P) (z (t j)) (z y) := main (by simp [t,y])
  exact ⟨z v,z y,z w,
    ⟨vx,_,_,_,off i 6,off i 7,.inl ⟨row i 6,row i 7,apex q i⟩⟩,.inr vy,
    ⟨yx,_,_,_,off i 0,off i 1,row i 0,row i 1⟩,yw,
    ⟨wx,_,_,_,off i 2,off i 3,row i 2,row i 3,earlier q i 3⟩,
    ⟨ty,_,_,_,off j 4,off j 5,row j 4,row j 5,earlier q j 5⟩⟩

theorem destinations (pos : 0 < L) (i : Fin m) :
    m/L ≤ (Ravel.relay (family m f) L (name q P) (point q (.inl (x i)))).card := by
  classical
  have inj : Function.Injective (fun j : Fin (2*m+4) => point q (.inl j)) :=
    (point_inj m q).comp Sum.inl_injective
  have idx (j : Fin m) :
      (family m f (name q P)).idxOf (point q (.inl (t j))) = j.val+2 := by
    rw [original]
    change (((List.finRange (2*m+4)).map Sum.inl).map (point q)).idxOf _ = _
    rw [List.map_map]
    exact rank _ inj (t j)
  have on (j : Fin m) : point q (.inl (t j)) ∈ family m f (name q P) := by
    rw [original]
    exact List.mem_map_of_mem (List.mem_map_of_mem (List.mem_finRange _))
  rw [← card_range (m/L)]
  apply card_le_card_of_injOn (fun h => 2/L+h)
  · intro h hh
    have lt := Nat.mul_lt_mul_of_pos_right (mem_range.mp hh) pos
    let j : Fin m := ⟨h*L,lt.trans_le (Nat.div_mul_le_self ..)⟩
    refine mem_image.mpr ⟨_,mem_filter.mpr ⟨List.mem_toFinset.mpr (on j),target f i j⟩,?_⟩
    rw [idx,add_comm]
    exact Nat.add_mul_div_right 2 h pos
  exact fun _ _ _ _ e => Nat.add_left_cancel e

theorem lower (m : ℕ) (pos : 0 < L) : m*(m/L) ≤ Ravel.budget (family m f) L := by
  let a (i : Fin m) := (name q (P (m := m)),point q (.inl (x i)))
  have inj : Function.Injective a := by
    intro i j eq
    have e := Sum.inl.inj (point_inj m q (congrArg Prod.snd eq))
    exact Fin.ext (Nat.add_right_cancel (Nat.add_right_cancel (congrArg Fin.val e)))
  have sub : univ.image a ⊆ pieceIncidences (family m f) univ := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    apply mem_pieceIncidences.mpr
    refine ⟨mem_univ _,?_⟩
    unfold a
    dsimp only
    rw [original]
    exact List.mem_map_of_mem (List.mem_map_of_mem (List.mem_finRange _))
  unfold Ravel.budget
  refine le_trans ?_ (sum_le_sum_of_subset sub)
  rw [sum_image inj.injOn]
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using
    sum_le_sum (s := univ) (fun i _ => destinations f pos (m := m) i)

end OnlineReachabilityPreservers.Fountain
