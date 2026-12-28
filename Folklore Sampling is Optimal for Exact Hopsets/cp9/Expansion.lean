import Anchors
namespace BH.Sample
open Finset
variable {V W : Type} {E : V → V → Prop} {F : W → W → Prop}
    {L : ℕ} {T : Finset V}

def Sampled (E : V → V → Prop) (L : ℕ) (T : Finset V) (u v : T) := Near E L u.val v.val

theorem expandNear (f : V → W) (edge : ∀ u v, E u v → Near F L (f u) (f v))
    {u v m} (p : Directed E u v m) : Near F (m*L) (f u) (f v) := by
  induction p with
  | nil => exact ⟨_,Nat.zero_le _,.nil _⟩
  | cons e _ ih =>
    obtain ⟨a,ha,pa⟩ := edge _ _ e
    obtain ⟨b,hb,pb⟩ := ih
    exact ⟨a+b,by rw [Nat.succ_mul]; omega,concat pa pb⟩

theorem chain (a : Anchors E L T) (u : T) (v : V) (m : ℕ) (p : Directed E u.val v m) :
    ∃ z : T, (∃ r, Directed (Sampled E L T) u z r) ∧ Near E L z.val v := by
  induction m using Nat.strong_induction_on generalizing u with
  | h m ih =>
    rcases a p with direct|⟨x,hx,hnear,j,hj,q⟩
    · exact ⟨u,⟨_,.nil _⟩,direct⟩
    obtain ⟨z,⟨r,rp⟩,endp⟩ := ih j hj ⟨x,hx⟩ q
    have edge : Sampled E L T u (⟨x,hx⟩ : T) := hnear
    exact ⟨z,⟨r+1,Directed.cons edge rp⟩,endp⟩

theorem liftSolution (a : Anchors E L T) (hl : 1 ≤ L) {K : Finset (T × T)} {D : ℕ}
    (sol : Shortcut (Sampled E L T) K D) :
    ∃ H : Finset (V × V), H.card ≤ K.card ∧ Shortcut E H ((D+2)*L) := by
  classical
  let f := fun e : T × T => (e.1.val,e.2.val)
  let H := K.image f
  let G := fun x y => E x y ∨ (x,y) ∈ H
  let G' := fun x y => Sampled E L T x y ∨ (x,y) ∈ K
  have lift {x y : V} {r} (p : Directed E x y r) : Directed G x y r :=
    mapPath (fun x => x) (fun _ _ e => Or.inl e) p
  have mapG (x y : T) (e : G' x y) : Near G L x.val y.val := by
    rcases e with ⟨r,hr,p⟩|he
    · exact ⟨_,hr,lift p⟩
    · exact ⟨1,hl,.cons (.inr (mem_image.mpr ⟨(x,y),he,rfl⟩)) (.nil _)⟩
  refine ⟨H,card_image_le,?_,?_⟩
  · intro e he
    obtain ⟨b,hb,rfl⟩ := mem_image.mp he
    obtain ⟨r,pr⟩ := sol.1 _ hb
    obtain ⟨w,_,pw⟩ := expandNear (fun x : T => x.val) (F:=E) (L:=L) (fun _ _ h => h) pr
    exact ⟨w,pw⟩
  rintro s t ⟨m,pm⟩
  rcases a pm with ⟨r,hr,p⟩|⟨x,hx,⟨b,hb,pb⟩,j,_,q⟩
  · exact ⟨r,by rw [Nat.add_mul]; omega,lift p⟩
  obtain ⟨z,reach,⟨c,hc,pc⟩⟩ := chain a ⟨x,hx⟩ t j q
  obtain ⟨l,hl',pl⟩ := sol.2 _ _ reach
  obtain ⟨r,hr,pr⟩ := expandNear (fun x : T => x.val) mapG pl
  have := Nat.mul_le_mul_right L hl'
  exact ⟨b+(r+c),by rw [Nat.add_mul]; omega,concat (lift pb) (concat pr (lift pc))⟩
end BH.Sample
#print axioms BH.Sample.liftSolution
