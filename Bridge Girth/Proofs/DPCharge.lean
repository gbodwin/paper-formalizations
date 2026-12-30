import DPPrepare
set_option autoImplicit false
namespace Bridge.Clean.Distance
open scoped Classical
variable {V R : Type} {G H D : List (V × V)} {x y z a b : V} {i j k n p T : Nat}
  {l m u v w : List (V × V)} {e d q : V × V}
variable {C : Costs V}

variable {S B : List (V × V)} {h : Nat}

theorem prepare (pos : Positive C G) (hop : Hopset C G S h)
    (M : List (V × V)) (a : M.length ≤ k) (cover : ∀ e∈S, ¬Built C G B e → e∈M) :
    ∃ F, F ⊆ G ∧ F.length ≤ k*(h+1) ∧ ∀ e∈S, Built C G (F++B) e := by
  induction k using Nat.strongRecOn generalizing M B with
  | ind k ih =>
    rcases next C G B M with all|⟨d,i,_,l,m,g⟩
    · refine ⟨[],by simp,by simp,fun e f => ?_⟩
      exact Classical.byContradiction (fun no => no (all _ (cover e f no)))
    obtain ⟨w,r,t,b⟩ := addOne m (fun e f u => g _ (cover e f u) u) pos hop
    let N := select M (fun e => e≠d)
    have lt : N.length < M.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨d,i,by simp⟩
    have z : ∀ e∈S, ¬Built C G (w++B) e → e∈N := by
      intro e f u
      exact sel.mpr ⟨cover e f (fun no => u (no.more (fun _ j => List.mem_append_right w j))),
        fun eq => u (eq ▸ b)⟩
    obtain ⟨F,r',t',b'⟩ := ih (k-1) (by omega) N (by omega) z
    refine ⟨F++w,List.append_subset.mpr ⟨r',r⟩,?_,by simpa only [List.append_assoc] using b'⟩
    have eq : k*(h+1) = (k-1)*(h+1)+(h+1) := by
      rw [← Nat.succ_mul, show (k-1).succ=k by omega]
    rw [List.length_append,eq]
    omega

theorem service (pos : Positive C G) (hop : Hopset C G S h) (ok : ∀ e∈S, Built C G B e)
    (D : List (V × V)) :
    ∃ F, F ⊆ G ∧ F.length ≤ D.length*h ∧ Keeps C G (F++B) D := by
  induction D with
  | nil => exact ⟨[],by simp,by simp,by simp [Keeps]⟩
  | cons d D ih =>
    obtain ⟨F,r,t,b⟩ := ih
    have claim : ∃ w, w ⊆ G ∧ w.length ≤ h ∧ Built C G (w++B) d := by
      by_cases s : Built C G B d
      · exact ⟨[],by simp,by simp,s⟩
      obtain ⟨_,g⟩ := failed s
      obtain ⟨m,_,j,k,u⟩ := hop g.1
      obtain ⟨w,v,r',t',p,q⟩ := k.expand (B:=B) pos (fun e i _ _ _ => ok e i)
      exact ⟨w,r',Nat.le_trans t' u,fun _ z => ⟨_,p,C.trans q (j.2 _ z.1)⟩⟩
    obtain ⟨w,i,j,k⟩ := claim
    refine ⟨F++w,List.append_subset.mpr ⟨r,i⟩,?_,?_⟩
    · rw [List.length_append,List.length_cons,Nat.succ_mul];omega
    intro e m
    rcases List.mem_cons.mp m with rfl|o
    · rw [List.append_assoc]
      exact k.more (fun _ a => List.mem_append_right F a)
    have g : Built C G (F++B) e := b _ o
    apply g.more
    intro u z
    simp only [List.mem_append] at *
    exact z.imp_left Or.inl

theorem fromHopset (nd : G.Nodup) (pos : Positive C G) (hop : Hopset C G S h)
    (D : List (V × V)) : ∃ H, H.Sublist G ∧ Preserves C G H D ∧
      H.length ≤ S.length*(h+1) + D.length*h := by
  obtain ⟨B,r,t,b⟩ := prepare (B:=[]) pos hop S (Nat.le_refl _) (fun _ a _ => a)
  rw [List.append_nil] at b
  obtain ⟨F,i,j,k⟩ := service pos hop b D
  let H := select G (fun e => e∈F++B)
  have subg : (F++B) ⊆ G := List.append_subset.mpr ⟨i,r⟩
  have incH : (F++B) ⊆ H := fun _ a => sel.mpr ⟨subg a,a⟩
  have short : H.length ≤ (F++B).length :=
    (List.Sublist.nodup (show H.Sublist G from sub) nd).length_le_of_subset
      (fun _ a => (sel.mp a).2)
  refine ⟨H,sub,Keeps.preserves ?_ (pos.stable.defined D),?_⟩
  · intro d a
    have g : Built C G (F++B) d := k _ a
    exact g.more incH
  rw [List.length_append] at short
  omega

end Bridge.Clean.Distance
