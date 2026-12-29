import Emulator
namespace Emulator
open SimpleGraph AdditiveLB
open scoped Classical
noncomputable section
variable {n m : ℕ}
abbrev Symbol (n : ℕ) := Option (Edge n × Fin (2*n*n+2))
abbrev Code (n m : ℕ) := Fin m → Symbol n

def Presents (c : Code n m) (H : Graph n) (w : Weight n) : Prop :=
  ∀ a b, (∃ i, c i = some (a,b)) ↔ a ∈ H.edgeSet ∧ b = bucket n (w a)

theorem represent (H : Graph n) (w : Weight n) (h : Nat.card H.edgeSet ≤ m) :
    ∃ c : Code n m, Presents c H w := by
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card H.edgeSet ≤ Fintype.card (Fin m) by
      rwa [Fintype.card_fin,← Nat.card_eq_fintype_card])
  let g : H.edgeSet → Symbol n := fun a ↦ some (a.val,bucket n (w a.val))
  refine ⟨Function.extend u g (fun _ ↦ none),fun a b ↦ ⟨?_,?_⟩⟩
  · rintro ⟨i,e⟩
    by_cases h : ∃ x, u x = i
    · obtain ⟨x,rfl⟩ := h
      rw [u.injective.extend_apply] at e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
      exact ⟨x.property,rfl⟩
    · simp [Function.extend,h] at e
  · rintro ⟨ha,rfl⟩
    exact ⟨u ⟨a,ha⟩,u.injective.extend_apply g _ _⟩

theorem agree {H K : Graph n} {w v : Weight n} {c : Code n m}
    (h : Presents c H w) (f : Presents c K v) :
    H = K ∧ ∀ a ∈ H.edgeSet, bucket n (w a) = bucket n (v a) := by
  have sub (a : Edge n) (ha : a ∈ H.edgeSet) :=
    (f a _).mp ((h a _).mpr ⟨ha,rfl⟩)
  refine ⟨edgeSet_inj.mp (Set.ext fun a ↦ ⟨fun ha ↦ (sub a ha).1,
    fun ha ↦ ((h a _).mp ((f a _).mpr ⟨ha,rfl⟩)).1⟩),fun a ha ↦ (sub a ha).2⟩

def answer (F : Graph n) (x y : Fin n) : Option ℝ :=
  if F.edist x y = ⊤ then none else some (F.edist x y).toNat

theorem close {G F H : Graph n} {w v : Weight n} {e E : ℝ}
    (h : Models G H w e) (f : Models F H v e) (he : e ≤ n) (le : 2*e+1 ≤ E)
    (same : ∀ a ∈ H.edgeSet, bucket n (w a) = bucket n (v a)) :
    Accurate G (answer F) E := by
  intro x y
  unfold answer
  by_cases top : F.edist x y = ⊤
  · rw [ite_eq_left top]
    by_contra bad
    obtain ⟨d,hd⟩ := ENat.ne_top_iff_exists.mp bad
    obtain ⟨j,hj,_⟩ := transfer h f he same hd.symm
    exact ENat.natCast_ne_top j (hj.symm.trans top)
  · rw [ite_eq_right top]
    obtain ⟨d,hd⟩ := ENat.ne_top_iff_exists.mp top
    obtain ⟨j,hj,b⟩ := transfer f h he (fun a ha ↦ (same a ha).symm) hd.symm
    obtain ⟨i,hi,c⟩ := transfer h f he same hj
    have eq : i = d := ENat.natCast_inj.mp (hi.symm.trans hd.symm)
    subst i
    simp only [← hd,ENat.toNat_natCast]
    exact ⟨j,hj,by linarith,by linarith⟩

theorem obstruction {b : ℕ} {S E e : ℝ} (hard : Hard (Fin n) S E)
    (he : e ≤ n) (le : 2*e+1 ≤ E) (hb : (b : ℝ) ≤ S)
    (room : Fintype.card (Code n m) ≤ 2^b) :
    ∃ G : Graph n, ∀ (H : Graph n) (w : Weight n), Nat.card H.edgeSet ≤ m → ¬ Models G H w e := by
  by_contra! all
  choose H w budget ok using all
  choose table ht using fun G ↦ represent (H G) (w G) (budget G)
  have cap : Fintype.card (Code n m) ≤ Fintype.card (Bits b) := by
    have h := count b
    rw [pow_succ] at h
    have p : 0 < 2^b := by positivity
    omega
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le cap
  let enc : Graph n → Bits b := fun G ↦ emb (table G)
  obtain ⟨G,bad⟩ := hard.2 b hb enc (fun z ↦ answer (Function.invFun enc z))
  let F := Function.invFun enc (enc G)
  have eq : table F = table G := emb.injective (Function.apply_invFun_apply (f := enc) (a := G))
  have t := ht F
  rw [eq] at t
  obtain ⟨i,j⟩ := agree (ht G) t
  exact bad (close (ok G) (i.symm ▸ ok F) he le j)
end
end Emulator
