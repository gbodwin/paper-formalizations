import WingCore
set_option autoImplicit false
namespace Bridge.Clean.Wing
open Origin
variable {P Q V W : Type} {E : Edge P V} {A : P → P → Prop}
  {F : Edge Q W} {B : Q → Q → Prop} {f : Q → P} {g : W → V}
  {k m : Nat} {r : Q} {v : Nat → W} {e : Nat → Q}

/-- Even if a sibling of the river was used, some two arcs are
distinct fragments visited in reverse physical order. -/
theorem fold (o : Orders E) (free : Free E A k) (ref : Refinement E A F B f g)
    (w : Witness F B r m v e) (limit : m+1≤k) :
    ∃ i j, i+1<j ∧ j<m ∧ f (e i)=f (e j) ∧ E (f (e j)) (g (v (j+1))) (g (v i)) := by
  apply Classical.byContradiction
  intro no
  have rise : Rising E m (g ∘ v) (f ∘ e) := by
    intro i j lt hj eq
    change f (e i)=f (e j) at eq
    rcases ref.blocks (w.paths i j lt hj) eq (w.step i (by omega)) (w.step j hj) with a|b
    · change E (f (e i)) (g (v i)) (g (v j))
      rw [← eq] at a
      exact o.trans (ref.maps (w.step i (by omega))) a
    have gap : i+1<j := by
      by_cases same : i+1=j
      · have a := ref.maps (w.step i (by omega))
        rw [same,eq] at a
        exact False.elim (o.irr (o.trans b (o.trans a (ref.maps (w.step j hj)))))
      omega
    exact False.elim (no ⟨i,j,gap,hj,eq,b⟩)
  have river := ref.maps w.river
  have done : ∀ i b, b≤i → i≤m → E (f r) (g (v b)) (g (v i)) →
      (∀ j, b≤j → j<i → f (e j)≠f r) → False := by
    intro i b hb hi up skip
    have ne : b≠i := fun eq => o.irr (eq ▸ up)
    have a : Walk E A (f r) (i-b) (fun j => g (v (b+j))) (fun j => f (e (b+j))) :=
      ⟨by omega,by simpa [show b+(i-b)=i by omega] using up,
        fun j hj => ref.maps (w.step _ (by omega)),
        fun j hj => ref.order (w.prior _ (by omega)) (skip _ (by omega) (by omega)),
        fun j hj => skip _ (by omega) (by omega)⟩
    exact eliminate o free a (fun x y xy yy => rise (b+x) (b+y) (by omega) (by omega))
      (by omega)
  have scan : ∀ i, i≤m → ∃ b, b≤i ∧ E (f r) (g (v b)) (g (v m)) ∧
      ∀ j, b≤j → j<i → f (e j)≠f r := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨0,Nat.le_refl _,river,by intros;omega⟩
    | succ i ih =>
      intro hi
      obtain ⟨b,hb,up,skip⟩ := ih (by omega)
      by_cases eq : f (e i)=f r
      · rcases ref.blocks (w.diff i hi) eq (w.step i hi) w.river with a|a
        · exact ⟨i+1,Nat.le_refl _,o.trans a river,by intros;omega⟩
        exact False.elim (done i b hb (by omega) (o.trans up a) skip)
      exact ⟨b,by omega,up,fun j h l => by
        by_cases h' : j=i
        · exact h'.symm ▸ eq
        exact skip j h (by omega)⟩
  obtain ⟨b,a,c,d⟩ := scan m (Nat.le_refl _)
  exact done m b a (Nat.le_refl _) c d

def atFold (F : Edge Q W) (B : Q → Q → Prop) (k : Nat)
    (f : Q → P) (g : W → V) (E : Edge P V) (late tip : Bool)
    (x : Q × W) (t : Rows Q W) :=
  ∃ r m v e, m+1≤k ∧ Witness (restrict F (inc t)) B r m v e ∧
    ∃ i j, i+1<j ∧ j<m ∧ f (e i)=f (e j) ∧ E (f (e j)) (g (v (j+1))) (g (v i)) ∧
      let a := if late then j else i
      x=(e a, v (if tip then a+1 else a))

theorem foldRole (o : Orders E) (free : Free E A k) (ref : Refinement E A F B f g)
    (late tip : Bool) : role F B k (atFold F B k f g E late tip) := by
  intro t h r m v e price w
  have a : Witness F B r m v e :=
    ⟨⟨w.pos,w.river.1,fun i mi => (w.step i mi).1,w.prior,w.diff⟩,w.nodes,w.paths⟩
  obtain ⟨i,j,p,q,c,d⟩ := fold o free ref a price
  let b := if late then j else i
  have bm : b<m := by unfold b;split <;> omega
  apply h (e b,v (if tip then b+1 else b)) _ ⟨r,m,v,e,price,w,i,j,p,q,c,d,rfl⟩
  cases tip
  · exact (w.step b bm).2.1
  exact (w.step b bm).2.2
end Bridge.Clean.Wing
