import SubsetFT.Regional
namespace SubsetFT.Path
open Directed Sharp Rect Scale Std
variable {n : Nat} {A : Type} [Zero A] [Add A] [LE A] [Scale A]
variable {s t x y u v : Fin n} {G : Rel n} {p : Fin n → Fin n}
variable {a b c : A} {w : Cost n A} {H : Edges n} {X S W : Hit.V n}

namespace Plan
variable {F : Plan n A}
def cheap (F : Plan n A) (x : Fin n) (W : Hit.V n) (d : A) :=
  ∀ y i, F.anc x y → Walk F.G F.w F.s y i → i ≤ d → y ∈ W

theorem oneFailure (F : Plan n A) (x : Fin n) (W : Hit.V n) :
    ∃ Z : Edges n, Z.length ≤ W.length ∧ ∀ v a, F.cheap x W a →
      Best (F.C x) F.w F.s v a → Within (F.store x Z) F.w F.s v a := by
  have pos : Positive (F.C x) F.w := fun _ _ e => F.pos e.1
  obtain ⟨p,out⟩ := makeTree pos F.s
  let Z := W.map fun i => (p i,i)
  refine ⟨Z,by simp [Z],?_⟩
  intro v a loc opt
  have h := out.2 opt
  clear opt
  induction h with
  | nil => exact ⟨_,.nil,le_refl _⟩
  | @step i j d q e ih =>
    have w := (Walk.step q e).mono out.1
    by_cases hj : F.anc x j
    · have mem := loc j _ hj (w.mono (cutSub _ _)) (le_refl _)
      obtain ⟨_,r,k⟩ := ih (fun _ _ hy r le => loc _ _ hy r
        (le_trans le (grow (nonneg pos e.1))))
      exact ⟨_,.step r ⟨⟨e.1.1,List.mem_append_left _ (List.mem_map.mpr
        ⟨j,mem,by rw [e.2]⟩)⟩,e.1.2⟩,(shift _ _ _).mpr k⟩
    exact easy hj w

def Can (F : Plan n A) (x t : Fin n) (W : Hit.V n) :=
  F.goal x t [] ∨ (F.anc x t ∧ F.Trip x t (fun a b => F.cheap x W (a+b)) [])

theorem fallback (F : Plan n A) (W X S : Hit.V n) (P : Fin n → Fin n → Prop)
    (all : ∀ x, x ∈ X → ∀ t, t ∈ S → P x t →
      F.Can x t W ∨ (∀ a, F.cheap x W a)) :
    ∃ Z : Edges n, Z.length ≤ X.length*W.length ∧
      ∀ x, x ∈ X → ∀ t, t ∈ S → P x t → F.goal x t Z := by
  obtain ⟨Z,l,k⟩ := bundle X (fun x D => ∀ v a, F.cheap x W a →
    Best (F.C x) F.w F.s v a → Within (F.store x D) F.w F.s v a)
    W.length (fun x => F.oneFailure x W)
  refine ⟨Z,l,?_⟩
  intro x hx t ht h
  obtain ⟨D,sub,d⟩ := k x hx
  apply growGoal sub
  rcases all x hx t ht h with (free|⟨xt,u,v,a,b,c,left,m,right,best,cap⟩)|loc
  · exact growGoal (by simp) free
  · obtain ⟨_,r,le⟩ := d v _ cap (best.left ((left.mono forget).append (m.mono (avoids xt)))
      (right.mono forget))
    rintro _ ⟨_,q,lt⟩
    exact ⟨_,r.append (right.mono (growStore (by simp))),le_trans ((shift _ _ _).mpr le)
      (le_trans (best.2 q) lt)⟩
  rintro _ ⟨_,q,lt⟩
  obtain ⟨_,best⟩ := shortest (fun _ _ e => F.pos e.1) q
  obtain ⟨_,r,le⟩ := d _ _ (loc _) best
  exact ⟨_,r,le_trans le (le_trans (best.2 q) lt)⟩

theorem fourth {m N k q K B : Nat} (hi : K*B*B ≤ 6*q) (sq : K*K ≤ 4*k)
    (l : m ≤ 84*(N*K*K*B)) :
    m^4 ≤ 588^4*N^4*k^3*q^2 := by
  calc
    m^4 ≤ (84*(N*K*K*B))^4 := Nat.pow_le_pow_left l _
    _ = 84^4*N^4*((K*K)^3*(K*B*B)^2) := by
      simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
      ac_rfl
    _ ≤ 84^4*N^4*((4*k)^3*(6*q)^2) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul (Nat.pow_le_pow_left sq _) (Nat.pow_le_pow_left hi _))
    _ = (84^4*4^3*6^2)*N^4*k^3*q^2 := by rw [Nat.mul_pow 4,Nat.mul_pow 6];ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))

theorem block (F : Plan n A) (W X S : Hit.V n) (nd : S.Nodup) (qx : X.length ≤ W.length)
    (P : Fin n → Fin n → Prop)
    (all : ∀ x, x ∈ X → ∀ t, t ∈ S → P x t → F.Can x t W ∨ (∀ a, F.cheap x W a)) :
    ∃ Z : Edges n, Z.length^4 ≤ 588^4*W.length^4*S.length^3*X.length^2 ∧
      ∀ x, x ∈ X → ∀ t, t ∈ S → P x t → F.goal x t Z := by
  by_cases empty : S = []
  · subst S;exact ⟨[],by simp,by simp⟩
  by_cases sl : S.length ≤ X.length
  · obtain ⟨K,B,pk,pb,lim,sq,lo,hi⟩ := threshold sl (List.length_pos_iff.mpr empty)
    have total := sumBound X (fun _ => W.length) W.length (fun _ _ => Nat.le_refl _)
    have bound : (X.map fun _ => W.length).sum ≤ budget W.length K B := by
      rw [Nat.mul_comm] at total
      exact Nat.le_trans total (Nat.mul_le_mul_left _ (by omega))
    have jobs : ∀ x, x ∈ X → ∀ t, t ∈ S →
        F.ReadyAt W x t (fun Z => P x t → F.goal x t Z) := by
      intro x hx t ht
      by_cases h : P x t
      · have ok : F.ReadyAt W x t (F.goal x t) := by
          rcases all x hx t ht h with (free|⟨xt,tr⟩)|loc
          · exact ⟨[],by simp,.inl free⟩
          · exact ready xt tr (by simp) (fun _ _ l => l)
          rcases initialTrip F x t (fun _ _ => True) (by simp) with free|⟨xt,Z,l,tr⟩
          · exact ⟨[],by simp,.inl free⟩
          exact ready xt tr l (fun _ _ _ => loc _)
        obtain ⟨Z,l,free|⟨xt,u,v,b,q,k,r⟩⟩ := ok
        · exact ⟨Z,l,.inl (fun _ => free)⟩
        exact ⟨Z,l,.inr ⟨xt,u,v,b,q,k,fun U w _ => r U w⟩⟩
      exact ⟨[],by simp,.inl (fun a => False.elim (h a))⟩
    obtain ⟨Z,l,k⟩ := regional F W X S (fun _ => W) (fun _ => W) (fun _ => W.length)
      (fun x t Z => P x t → F.goal x t Z) (fun _ _ _ _ sub h a => growGoal sub (h a))
      nd pk pb lim qx bound (fun _ _ _ h => ⟨h,fun _ a => a,Nat.le_refl _⟩) jobs
    exact ⟨Z,fourth hi sq l,k⟩
  obtain ⟨Z,l,k⟩ := fallback F W X S P all
  refine ⟨Z,Nat.le_trans (Nat.pow_le_pow_left l _) ?_,k⟩
  rw [Nat.mul_pow,Nat.mul_comm (X.length^4),show X.length^4 = X.length^2*X.length^2 by
    rw [← Nat.pow_add],← Nat.mul_assoc]
  have h := Nat.pow_le_pow_left (Nat.le_of_not_ge sl) 2
  have h' := Nat.pow_le_pow_right (List.length_pos_iff.mpr empty) (show 2 ≤ 3 by decide)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (by simpa using Nat.mul_le_mul_right (W.length^4) (show 1 ≤ 588^4 by decide))
    (Nat.le_trans h h'))
end Plan
end SubsetFT.Path
