import PartialEFT.WilsonOps
namespace PartialEFT.Suzuki.Return
variable {K : Type} [Field K] (T : Twist K) (a b : K)

def character (x : Weight) := a^x.a * (T.aut a)^x.b * b^x.c * (T.aut b)^x.d

def diagonal (s : K) (v : Space K) : Space K :=
  fun i => s * character T a b (weight i.val) * v i

theorem char_plus (x y : Weight) :
    character T a b (plus x y) = character T a b x * character T a b y := by
  simp only [character,plus,pow_add]
  ring

theorem char_twist (x : Weight) :
    character T a b (twistWeight x) = T.aut (character T a b x) := by
  simp only [twistWeight,character,map_mul,map_pow,T.twice,pow_mul]
  ring

theorem diag_term (s : K) (v w : Space K) (t : ℕ) :
    term T (diagonal T a b s v) (diagonal T a b s w) t =
    (s^2*T.aut s*character T a b (degree t))*term T v w t := by
  have h1 : (slot (first t)).val = first t := by simp [first,slot]
  have h2 : (slot (second t)).val = second t := by simp [second,slot]
  have h3 : (slot (third t)).val = third t := by simp [third,slot]
  simp only [term,atSlot,diagonal,h1,h2,h3,degree,char_plus,char_twist,map_mul]
  ring

theorem diag_row (s : K) (v w : Space K) {r : Row} (d : Weight)
    (h : ∀ t ∈ r, degree t = d) :
    total (term T (diagonal T a b s v) (diagonal T a b s w)) r =
      s^2*T.aut s*character T a b d * total (term T v w) r := by
  unfold total
  rw [← List.sum_map_mul_left]
  congr 1
  exact List.map_congr_left (fun t ht => by rw [diag_term,h t ht])

def Relations (B : Book) (v w : Space K) :=
  ∀ j < 1024, total (term T v w) (B j).row = 0

variable {T} {B : Book} {v w : Space K}

theorem passed (h : ∀ j < 1024, test B j = true) (i : ℕ) (hi : i < 1024) :
    (∀ t ∈ (B i).row, degree t = (B i).deg ∧ t ≠ 1 ∧ t ≠ 703) ∧
    agrees B (B i).row rho (B i).r = true ∧ agrees B (B i).row sigma (B i).s = true ∧
    agrees B (B i).row long (B i).l = true ∧ agrees B (B i).row short (B i).t = true := by
  simpa only [test,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,bne_iff_ne,and_assoc]
    using h i hi

theorem Relations.torus (H : Relations T B v w)
    (cert : ∀ j < 1024, test B j = true) (s : K) :
    Relations T B (diagonal T a b s v) (diagonal T a b s w) := by
  intro j hj
  rw [diag_row _ _ _ _ _ _ (B j).deg (fun t ht => ((passed cert j hj).1 t ht).1),H j hj,mul_zero]

variable [CharP K 2]

theorem Relations.applyOp (H : Relations T B v w) (M : Op)
    (pres : ∀ j < 1024, ∃ r, agrees B (B j).row M r = true) :
    Relations T B (move M v) (move M w) := by
  intro j hj
  obtain ⟨r,hr⟩ := pres j hj
  have e := beq_iff_eq.mp hr
  rw [← pull_row,same _ e,flat]
  exact vanish _ (fun t _ => H (t%1024) (by omega))

end PartialEFT.Suzuki.Return
