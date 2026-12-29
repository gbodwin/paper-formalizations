import VeryFaulty.Bundle
set_option synthInstance.maxSize 4096
namespace VeryFaulty.Unit.Tracks
open Corridor Sum Finset
variable {S P A C : Type} {h : ℕ} (T : System S P A h) (c₀ : C)
  [DecidableEq A] [DecidableEq C]

def joint : RouteId S A C → Fin h → V S P A C h × V S P A C h
  | (c,s,t,a,b),i =>
    (inl (arrive c i (T.pos s a i.succ) (T.pos t b i.castSucc) a),
     inl (leave c i (T.pos s a i.succ) (T.pos t b i.castSucc) b))

omit [DecidableEq A] [DecidableEq C] in
theorem exclusive (r u : RouteId S A C) (i j : Fin h) (e : joint T r i = joint T u j) :
    r = u ∧ i = j := by
  rcases r with ⟨c,s,t,a,b⟩
  rcases u with ⟨d,x,y,v,w⟩
  simp only [joint,arrive,leave,Prod.mk.injEq,inl.injEq,inr.injEq] at e
  obtain ⟨⟨rfl,rfl,p,q,rfl⟩,_,_,_,_,rfl⟩ := e
  rw [T.inj _ _ p,T.inj _ _ q]
  exact ⟨rfl,rfl⟩

variable (c : C) (s t : S) (a b : A)
def window (j g n : ℕ) := min (n-j) g
def mark (j g : ℕ) : Site P A C h → ℕ
  | inl (k,i,p,q) => shift h (status T s t a b i i p q)
      (if k = c then window j g i.val else 0)
  | inr (inl (k,i,p,q,u)) => shift h (status T s t a b i.succ i.castSucc p q)
      (if k = c then window j g (if u = a then i.val else i.val+1) else 0)
  | inr (inr (k,i,p,q,v)) => shift h (status T s t a b i.succ i.castSucc p q)
      (if k = c then window j g (if v = b then i.val+1 else i.val) else 0)

theorem mark_lane (j g : ℕ) (d : Lane S P A C h) :
    mark T c s t a b j g (dst T d) ≤ mark T c s t a b j g (src T c₀ d) ∧
    mark T c s t a b j g (src T c₀ d) ≤ mark T c s t a b j g (dst T d) + (h+1) := by
  rcases d with ⟨_|_,k,i,x,p,u⟩ <;>
    simp only [src,dst,hub,arrive,leave,mark,status,Fin.val_castSucc,Fin.val_succ,window]
  · apply shift_transition (by split <;> omega) (by split_ifs <;> omega)
      (combine_left (T.down s a x u i))
    intro h₁ h₂
    have := T.unique s a x u i (both.mp h₁).1 (both.mp h₂).1
    subst u
    unfold copyAt; simp only [Fin.val_castSucc,ite_true]; split_ifs <;> simp_all
  · apply shift_transition (by split_ifs <;> omega) (by split <;> omega)
    · left
      unfold combine
      split
      · exact T.down t b x u i
      exact le_rfl
    intro h₁ h₂
    have := T.unique t b x u i (both.mp h₁).2 (both.mp h₂).2
    subst u; simp

theorem mark_turn (H : Edges (V S P A C h)) (j g : ℕ)
    (missing : ∀ i : Fin h, j ≤ i.val → i.val < j+g → joint T (c,s,t,a,b) i ∉ H)
    (v w : Site P A C h) (he : turn T (fun _ => true) v w) (present : (inl v,inl w) ∈ H) :
    mark T c s t a b j g w ≤ mark T c s t a b j g v ∧
    mark T c s t a b j g v ≤ mark T c s t a b j g w + 2 := by
  rcases v with _|⟨k,i,p,q,u⟩|_ <;> rcases w with _|_|⟨k',i',p',q',v⟩ <;>
    simp only [turn] at he
  obtain ⟨rfl,rfl,rfl,rfl,_⟩ := he
  have bad : status T s t a b i.succ i.castSucc p q = 1 → k = c → u = a → v = b →
      j ≤ i.val → i.val < j+g → False := by
    intro h r e f lo hi
    subst k u v
    obtain ⟨hp,hq⟩ := both.mp h
    rw [(T.exact_pos _ _ _ _).mp hp,(T.exact_pos _ _ _ _).mp hq] at present
    exact missing i lo hi present
  simp only [mark,shift,window]
  by_cases inside : j ≤ i.val ∧ i.val < j+g <;> split_ifs <;> first | omega | exfalso; apply bad <;> first | assumption | omega

variable [Fintype S] [Fintype P] [Fintype A] [Fintype C]
theorem lost (H : Edges (V S P A C h)) (sub : H ⊆ G T c₀ (fun _ => true)) (j g : ℕ)
    (endpt : j+g ≤ h)
    (missing : ∀ i : Fin h, j ≤ i.val → i.val < j+g → joint T (c,s,t,a,b) i ∉ H) :
    Far H (X T c₀ (s,t)) (Y (y T (c,s,t,a,b))) (length h+g) := by
  let D := links T c₀ (fun _ => true)
  let K : Links (Site P A C h) (Lane S P A C h) :=
    {D with turn := fun v w => D.turn v w ∧ (inl v,inl w) ∈ H}
  have incl : H ⊆ graph K h := by
    rintro ⟨v|v,w|w⟩ e <;> have z := sub e <;> rw [G,mem] at z <;> rw [mem]
    · exact ⟨z,e⟩
    all_goals exact z
  let φ := fun v => base v + mark T c s t a b j g v
  have hf : Feasible (graph K h) one (interpolate K φ) := by
    apply extend
    · intro v w he
      have := mark_turn T c s t a b H j g missing v w he.1 he.2
      simp only [φ,base_turn T (fun _ => true) v w he.1]
      omega
    intro d _
    have := mark_lane T c₀ c s t a b j g d
    simp only [φ,K,D,links,base_step T c₀ d]
    omega
  have r (i : Fin (h+1)) :
      status T s t a b i i (T.pos s a i) (T.pos t b i) = 1 :=
    both.mpr ⟨(T.exact_pos _ _ _ _).mpr rfl,(T.exact_pos _ _ _ _).mpr rfl⟩
  have r₀ := r 0
  rw [T.initial,T.initial] at r₀
  intro d p
  have last : window j g h = g := by unfold window; omega
  have first : window j g 0 = 0 := by simp [window]
  simpa [interpolate,X,Y,hub,base,length,floorAt,φ,mark,y,r₀,r,shift,last,first]
    using potential hf (p.mono incl)

theorem rich (hh : 0 < h) {g m : ℕ} (hm : m*g ≤ h) :
    Rich (G T c₀ (fun _ => true)) (fun r => X T c₀ (x r)) (y := fun r => Y (y T r))
      (length h) g (Fintype.card (RouteId S A C) * m) := by
  classical
  refine ⟨clean T c₀ _,fun i j => separated T c₀ _ _ _,?_,?_⟩
  · rintro ⟨c,s,t,a,b⟩
    exact route T c₀ hh _ c s t a b rfl
  intro H sub hc
  by_contra! ok
  have hit (r : RouteId S A C) (k : Fin m) :
      ∃ i : Fin h, k.val*g ≤ i.val ∧ i.val < k.val*g+g ∧ joint T r i ∈ H := by
    by_contra! miss
    rcases r with ⟨c,s,t,a,b⟩
    apply ok (c,s,t,a,b)
    exact lost T c₀ c s t a b H sub _ _ (by
      rw [← Nat.succ_mul]; exact (Nat.mul_le_mul_right _ k.isLt).trans hm) miss
  choose f hf using hit
  let e (p : RouteId S A C × Fin m) := joint T p.1 (f p.1 p.2)
  have hi : Function.Injective e := by
    rintro ⟨r,i⟩ ⟨u,j⟩ eq
    obtain ⟨rfl,hij⟩ := exclusive T r u _ _ eq
    change f r i = f r j at hij
    have h₁ := hf r i
    have h₂ := hf r j
    have same : i.val = j.val := by
      rcases lt_trichotomy i.val j.val with l|l|l
      · have := Nat.mul_le_mul_right g (show i.val+1 ≤ j.val from l)
        rw [Nat.succ_mul] at this; omega
      · exact l
      · have := Nat.mul_le_mul_right g (show j.val+1 ≤ i.val from l)
        rw [Nat.succ_mul] at this; omega
    rw [Fin.ext same]
  have hs : univ.image e ⊆ H := by
    intro a ha
    obtain ⟨⟨r,i⟩,_,rfl⟩ := mem_image.mp ha
    exact (hf r i).2.2
  have := card_le_card hs
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_prod,Fintype.card_fin] at this
  omega
end VeryFaulty.Unit.Tracks
