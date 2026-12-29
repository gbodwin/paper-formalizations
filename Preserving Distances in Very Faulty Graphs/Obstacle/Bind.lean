import Obstacle.Double
import VeryFaulty.OracleFamily
namespace VeryFaulty.Unit.AB
open Identify Finset Sum
variable {V I J R : Type} {d e g m : ℕ}

theorem grid [Fintype J] (hg : 0 < g) (cap : Fintype.card J ≤ e*m) (space : m*g < e)
    (he : 0 < e) :
    ∃ z : J ↪ Fin e × Fin e, Function.Injective (fun j => pin he (z j).1 (z j).2) ∧
      (∀ x, radius (z x).2 + g ≤ 3*e) ∧
      ∀ x y, x ≠ y → (z x).1 = (z y).1 →
        radius (z x).2 + g ≤ radius (z y).2 ∨ radius (z y).2 + g ≤ radius (z x).2 := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card J ≤ Fintype.card (Fin e × Fin m) by simpa)
  let b := fun j : Fin m => (⟨(j.val+1)*g,
    lt_of_le_of_lt (Nat.mul_le_mul_right g j.isLt) space⟩ : Fin e)
  have sep (x y : Fin m) (h : x < y) : (b x).val + g ≤ (b y).val := by
    simp only [b]
    rw [Nat.succ_mul y.val]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right g h) _
  have bi : Function.Injective b := by
    intro x y eq
    rcases lt_trichotomy x y with h|rfl|h
    · have := sep x y h; omega
    · rfl
    · have := sep y x h; omega
  let z : J ↪ Fin e × Fin e := ⟨fun j => ((f j).1,b (f j).2), fun _ _ eq =>
    f.injective (Prod.ext (Prod.mk.inj eq).1 (bi (Prod.mk.inj eq).2))⟩
  refine ⟨z,?_,?_,?_⟩
  · intro x y eq
    have h := Prod.mk.inj (inr.inj eq)
    exact z.injective (Prod.ext h.1 (Prod.mk.inj (inr.inj h.2)).1)
  · intro x
    have h : g ≤ (z x).2.val := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    unfold radius Comb.gap; omega
  · intro x y ne eq
    have sm : (z x).2.val+g ≤ (z y).2.val ∨ (z y).2.val+g ≤ (z x).2.val := by
      rcases lt_trichotomy (f x).2 (f y).2 with h|h|h
      · exact .inl (sep _ _ h)
      · exact (ne (f.injective (Prod.ext eq h))).elim
      · exact .inr (sep _ _ h)
    unfold radius Comb.gap; omega

variable [DecidableEq V] {X : I → V} {Y : J → V} {K : Edges V}
  {u : I → Fin d} {v : J ↪ Fin e × Fin e} {he : 0 < e}
  (M : Layout X Y (fun i => leaf (u i)) (fun j => pin he (v j).1 (v j).2))

theorem isolated (hon : On K M.Z) {x y : V} (r : (y,x) ∈ K)
    (l : (x,y) ∈ lift M.left (tree d) ∨ (x,y) ∈ lift M.right (tree2 he)) : False := by
  rcases l with l|l
  · obtain ⟨⟨a,b⟩,h,eq⟩ := mem_image.mp l
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨i,rfl⟩ := M.meetL a (hon r).2
    obtain ⟨j,rfl⟩ := M.meetL b (hon r).1
    rw [tree,Comb.mem] at h
    exact notMem_empty _ h.2
  · obtain ⟨⟨a,b⟩,h,eq⟩ := mem_image.mp l
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨i,rfl⟩ := M.meetR a (hon r).2
    obtain ⟨j,rfl⟩ := M.meetR b (hon r).1
    exact detached _ _ _ _ _ h

theorem assembled (hon : On K M.Z) (cl : Clean K) :
    Clean (unionGraph M (tree d) K (tree2 he)) := by
  have cross {a b : V} (l : (a,b) ∈ lift M.left (tree d)) (r : (b,a) ∈ lift M.right (tree2 he)) : False := by
    obtain ⟨⟨x,y⟩,_,eq⟩ := mem_image.mp l
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨s,_,eq⟩ := mem_image.mp r
    exact M.apart y s.1 (Prod.mk.inj eq).1.symm
  intro a b h q
  simp only [unionGraph,mem_union] at h q
  rcases h with (l|m)|r <;> rcases q with (l'|m')|r'
  · exact cleanLift _ (Comb.clean 0 trivialTree baseGood.simple) l l'
  · exact isolated M hon m' (.inl l)
  · exact cross l r'
  · exact isolated M hon m (.inl l')
  · exact cl m m'
  · exact isolated M hon m (.inr r')
  · exact cross l' r
  · exact isolated M hon m' (.inr r)
  · exact cleanLift _ (simple2 he) r r'

theorem safe (hon : On K M.Z) (i : I) (j : J) :
    ∀ a ∈ K, a ∉ damage M (cut (u i)) (fail2 he (v j).1 (v j).2) := by
  rintro ⟨x,y⟩ h f
  have z : On ({(y,x)} : Edges V) M.Z := by
    intro a b w
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (mem_singleton.mp w)
    exact (hon h).symm
  apply isolated M z (mem_singleton_self _)
  rcases mem_union.mp f with l|r
  · exact .inl (image_mono _ (cut_spec _).1 l)
  · exact .inr (image_mono _ (cut2 _ _ _).1 r)

variable [Fintype V] [Fintype R] {H : (R → Bool) → Edges V}
  {x : R → I} {y : R → J} {L β : ℕ}

theorem lower (hd : 0 < d) (su : Spaced u g)
    (shorter : ∀ j, radius (v j).2 + g ≤ 3*e)
    (apart : ∀ i j, i ≠ j → (v i).1 = (v j).1 →
        radius (v i).2 + g ≤ radius (v j).2 ∨ radius (v j).2 + g ≤ radius (v i).2)
    (hon : ∀ b, On (H b) M.Z) (h : Code H X Y x y L g) (hg : 2*β < g) :
    ∃ Z : OracleFamily, Fintype.card Z.V = Fintype.card V ∧ Z.Requires β (Fintype.card R) := by
  classical
  let G := fun b => unionGraph M (tree d) (H b) (tree2 he)
  let Z : OracleFamily := ⟨V,R → Bool,G,M.left (root hd),M.right (top he),M.apart _ _,
    fun b => assembled M (hon b) (h.clean b)⟩
  refine ⟨Z,rfl,?_⟩
  intro State inst bits lt enc dec ok
  have inj : Function.Injective (fun b => enc (G b)) := by
    intro b c eq
    change enc (G b) = enc (G c) at eq
    funext r
    let i := x r
    let j := y r
    let F := cut (u i)
    let D := fail2 he (v j).1 (v j).2
    let Q := damage M F D
    let a := radius (u i)
    let l := stem (v j).1 + radius (v j).2
    have left := lemmaB7 hd u su i
    have right := double he v shorter apart j
    have read (w) : a+L+l+β ∈ dec (enc (G w)) Q ↔ w r = true := by
      have legal : Q ⊆ G w := by
        intro p m
        rcases mem_union.mp m with m|m
        · exact mem_union_left _ (mem_union_left _ (image_mono _ (cut_spec _).1 m))
        · exact mem_union_right _ (image_mono _ (cut2 _ _ _).1 m)
      have budget : Q.card ≤ 3 := (card_union_le _ _).trans
        (Nat.add_le_add (card_image_le.trans (cut_spec _).2) (card_image_le.trans (cut2 _ _ _).2))
      have erase : G w \ Q = unionGraph M (tree d \ F) (H w) (tree2 he \ D) :=
        erase_outer M (safe M (hon w) i j)
      constructor
      · intro ans
        by_contra! no
        obtain ⟨m,p,le⟩ := (ok w legal budget _).2 ans
        change Walk (G w \ Q) one (M.left (root hd)) (M.right (top he)) m at p
        rw [erase] at p
        have lb : a+L+l+g ≤ m := shield M (hon w) (h.sep w) left right
          (h.no w r (by simpa using no)) m p
        omega
      · intro yes
        apply (ok w legal budget _).1
        refine ⟨a+L+l,?_,le_rfl⟩
        change Walk (G w \ Q) one _ _ _
        rw [erase]
        exact short M left.route right.route (h.yes w r yes)
    exact Bool.eq_iff_iff.mpr (by rw [← read b,← read c,eq])
  have count : 2^Fintype.card R ≤ Fintype.card State := by
    simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ inj
  by_contra! hn
  exact lt.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) hn).trans count)
end VeryFaulty.Unit.AB
