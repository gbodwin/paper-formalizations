import VeryFaulty.Tangent
set_option synthInstance.maxSize 4096
namespace VeryFaulty.Unit.Tangent
open Finset Sum

variable {h : ℕ} {C U : Type}
def score (a : Group h) (i : Fin (h+1)) (p : Point h) : ℤ :=
  p.2.val + (i.val : ℤ)*a.1.val^2 - 2*a.1.val*p.1.val
theorem equal (a : Group h) (r s : Fin h) (i : Fin (h+1)) :
    score a i (pos a r s i) = a.2.val := by
  simp [score,pos]; ring

theorem loss (a b : Group h) (r s : Fin h) (i : Fin h) :
    score a i.succ (pos b r s i.succ) =
      score a i.castSucc (pos b r s i.castSucc) + ((b.1.val : ℤ) - a.1.val)^2 := by
  simp [score,pos]; ring

variable (M : Matching C (Group h) U) (c : C) (a : Group h) (r s cut : Fin h)

/-- Forward reachability overestimate after removing one designated edge. -/
def lit : V C U h → Prop
  | inl (inl z) => (M.left c a,r) = z
  | inl (inr z) => (M.right c a,s) ≠ z
  | inr (d,i,p) =>
    (d ≠ c ∧ ∃ b, M.left c a = M.left d b) ∨
    (d = c ∧ (a.2.val < score a i p ∨
      ∃ j, p = pos a r j i ∧ (j ≠ s ∨ i.val ≤ cut.val)))

theorem forward {v w : V C U h}
    (e : Arc M v w) (ne : (v,w) ≠ edge (c,a,r,s) cut) :
    lit M c a r s cut v → lit M c a r s cut w := by
  cases e with
  | enter z =>
    rcases z with ⟨d,b,u,j⟩
    simp only [X,x,site,lit,Prod.mk.injEq]
    rintro ⟨eq,rfl⟩
    by_cases hd : d = c
    · subst d
      obtain rfl := (M.induced c a c b a eq rfl).2.1
      exact .inr ⟨rfl,.inr ⟨j,rfl,.inr (Nat.zero_le _)⟩⟩
    exact .inl ⟨hd,b,eq⟩
  | step z i =>
    rcases z with ⟨d,b,u,v⟩
    simp only [site,lit]
    rintro (other | ⟨rfl,ok⟩)
    · exact .inl other
    refine .inr ⟨rfl,?_⟩
    rw [loss]
    rcases ok with gt|⟨j,ep,hj⟩
    · exact .inl (lt_of_lt_of_le gt (le_add_of_nonneg_right (sq_nonneg _)))
    by_cases dir : b.1 = a.1
    · obtain ⟨eb,eu,ev⟩ := identify ep dir; subst b u v
      refine .inr ⟨j,rfl,?_⟩
      by_cases js : j = s
      · subst j
        have hne : i ≠ cut := by intro h; subst i; exact ne rfl
        simp only [Fin.val_castSucc,Fin.val_succ] at *
        omega
      exact .inl js
    · left
      rw [ep,equal]
      have nz : (b.1.val : ℤ) - a.1.val ≠ 0 := by
        intro hz; exact dir (Fin.ext (by omega))
      exact lt_add_of_pos_right _ (sq_pos_of_ne_zero nz)
  | exit z =>
    rcases z with ⟨d,b,u,v⟩
    simp only [site,Y,y,lit]
    rintro ok eq
    obtain ⟨he,rfl⟩ := Prod.mk.inj eq
    rcases ok with ⟨bad,k,hk⟩|⟨rfl,ok⟩
    · exact bad (M.induced c a d k b hk he).1
    obtain rfl := (M.induced d a d a b rfl he).2.2
    rcases ok with g|⟨j,ep,hj⟩
    · rw [equal] at g; omega
    obtain ⟨_,rfl,rfl⟩ := identify ep rfl
    simp at hj
    omega

variable [Fintype C] [Fintype U]
theorem blocked (H : Edges (V C U h)) (sub : H ⊆ E M) (miss : edge (c,a,r,s) cut ∉ H) :
    Far H (X (M.left c a,r)) (Y (M.right c a,s)) (h+2+1) := by
  classical
  let p := fun v => level v + if lit M c a r s cut v then 0 else 1
  have hf : Feasible H one p := by
    intro v w hw
    have e := (mem M).mp (sub hw)
    have f := forward M c a r s cut e (fun eq => miss (eq ▸ hw))
    simp only [p,graded M e,one]
    split_ifs <;> first | omega | solve_by_elim
  intro d q
  simpa [p,level,lit,X,Y] using potential hf q

theorem inner :
    Inner (E M) X Y (h+2) 1 (Fintype.card C * h^7) := by
  classical
  refine ⟨clean M,separated M,?_⟩
  intro H sub hc
  let F := fun z : PathId C h × Fin h => (edge z.1 z.2 : V C U h × V C U h)
  have big : (univ.image F).card = Fintype.card C * h^7 := by
    rw [card_image_of_injective _ inj,card_univ]
    simp only [PathId,Group,Fintype.card_prod,Fintype.card_fin]
    ring
  obtain ⟨e,he,miss⟩ := not_subset.mp (show ¬ univ.image F ⊆ H by
    intro hs; exact hc.not_ge (big ▸ card_le_card hs))
  obtain ⟨⟨⟨d,b,i,j⟩,k⟩,_,rfl⟩ := mem_image.mp he
  exact ⟨_,_,route M (d,b,i,j),blocked M d b i j k H sub miss⟩
end VeryFaulty.Unit.Tangent
