import Hierarchy.HopPack
set_option autoImplicit false
namespace Hierarchy.Hop.Outer
open Classical
open Product (Stage index index_val localVal live)
noncomputable section
variable {P Q V S X : Type} {d t r c : ℕ}
variable (B : Net P Q V d t r c) (F : Frame P S X (r+1))

def stop (q : S × Q) (i : ℕ) (b : Bool) : Stage X V r :=
  gate B r i (trace B F q i) b ((B.orient i).ask q.2 b)

theorem cross (q : S × Q) {i : ℕ} (hi : live r i) :
    ∃ m, Walk (edge B F) (stop B F q i false) (stop B F q i true) m := by
  obtain ⟨m,w⟩ := (B.orient i).route q.2
  let f : V → Stage X V r := fun v => (index r i,trace B F q i,some v)
  have e : (index r i).val = i := index_val (by unfold live at hi; omega)
  have h : ∀ a b, (B.orient i).edge a b → edge B F (f a) (f b) := by
    intro a b he
    apply edge.inner (index r i) (by rwa [e])
    rwa [e]
  exact ⟨m,by simpa only [stop,gate,hi,↓reduceIte,f] using w.map f h⟩

theorem travel (q : S × Q) {i : ℕ} (hi : i < r+1) :
    edge B F (stop B F q i true) (stop B F q (i+1) false) := by
  obtain ⟨ok,e⟩ := F.follows q.1 (B.ask q.2) i hi
  simpa [stop,trace,Net.exit,Net.enter,e] using edge.bridge (B := B) (F := F) hi ok

def boundary (V : Type) (r : ℕ) (b : Bool) (x : X) : Stage X V r :=
  (index r (if b then r+1 else 0), x, none)
def ask (q : S × Q) (b : Bool) := trace B F q (if b then r+1 else 0)

theorem route (q : S × Q) :
    ∃ m, Walk (edge B F) (boundary V r false (ask B F q false))
      (boundary V r true (ask B F q true)) m := by
  have h : ∀ i, i ≤ r → ∃ m, Walk (edge B F) (stop B F q 0 true) (stop B F q i true) m := by
    intro i hi
    induction i with
    | zero => exact ⟨_,.nil _⟩
    | succ i ih =>
      obtain ⟨_,w⟩ := ih (by omega)
      obtain ⟨_,g⟩ := cross B F q (i := i+1) ⟨by omega,hi⟩
      exact ⟨_,(w.join (.step (travel B F q (by omega)))).join g⟩
  obtain ⟨_,w⟩ := h r le_rfl
  have hw := w.join (.step (travel B F q (i := r) (by omega)))
  exact ⟨_,by simpa [stop,gate,boundary,ask,live] using hw⟩

variable [Inhabited V] [Inhabited S]

def build (hr : 0 < r) (ht : 0 < t) (hc : 0 < c) :
    Net X (S × Q) (Stage X V r) (dist d t r) (r*t) r (2*c) where
  port := boundary V r
  ask := ask B F
  inject := fun _ _ e => identify F (by omega) B.inject e
  edge := edge B F
  level := level B
  bonus := bonus B F
  bounded := level_le B
  ends b x := by cases b <;> simp [level,boundary,localVal,start,dist,index,live]
  rises _ _ := ascending B F ht
  route := route B F
  cap := bonus_le B F
  atEnds q b := by cases b <;> simp [bonus,boundary,ask,amount,localVal,index,live]
  unit q _ _ := unit B F q
  pack _ _ _ := pack B F hc
end
end Hierarchy.Hop.Outer
