import PackCell
namespace GraphRegularity.Gate.Pack
open Addr Machine PositiveSelector NotesBridge SelectorRun Cost
variable {n b w k l : ℕ} {A : QMat n} {d : Fin n → ℕ} {r : Bank} {a c : Cmd}
open LP
theorem singleton {α β : Type} (l : List α) (f : α → β) : (l.flatMap fun i => [f i]) = l.map f := by
  induction l <;> simp_all
theorem product {α β : Type} (l : List α) (y : List β) : (l ×ˢ y) = l.flatMap (fun i => y.map (Prod.mk i)) := by
  induction l <;> simp_all [List.product_cons]
def coords (x : Bool → Cmd) (z : Cmd) :=
  join (each .i (x true ⋉ .save)) (join (each .i (x false ⋉ .save)) (each .i (each .j (z ⋉ .save))))
def length (n b : ℕ) :=
  let u := eachTime n (slot n b)
  both u (both u (eachTime n u))
def Same (r t : Bank) := r .p = t .p ∧ r .q = t .q
def Cell (A : QMat n) (d : Fin n → ℕ) (b : ℕ) (r : Bank) (a : Cmd) (x : ℚ) :=
  Atom A d b r a (time n (Wd n b)) x
theorem columns (h : Loop n r) (x : Bool → Cmd) (z : Cmd) (f : Var n → ℚ)
    (hv : ∀ (t : Bank) (a : Bool) (i : Fin n), Ready n t → Ref t .i i → Same r t →
      Cell A d b t (x a) (f (.inl (a,i))))
    (hm : ∀ (t : Bank) (i j : Fin n), Ready n t → Ref t .i i → Ref t .j j → Same r t →
      Cell A d b t z (f (.inr (i,j)))) :
    Emit A d (Wd n b) r (coords x z) (length n b) ((coordinates n).map f) := by
  have row (a : Bool) : Emit A d (Wd n b) r (each .i (x a ⋉ .save))
      (eachTime n (slot n b)) ((List.finRange n).map fun i => f (.inl (a,i))) := by
    have t := many (z:=.i) h.hn (by decide) h.hi (fun i => [f (.inl (a,i))])
      (fun i => (hv _ a i (h.toReady.set .i i.val (by decide) (by decide) (by decide))
        ⟨by simp [put],by decide,by decide⟩ (by simp [Same,put])).save le_rfl)
    simpa only [singleton] using t
  have mat : Emit A d (Wd n b) r (each .i (each .j (z ⋉ .save)))
      (eachTime n (eachTime n (slot n b)))
      ((List.finRange n).flatMap fun i => (List.finRange n).map fun j => f (.inr (i,j))) := by
    apply many (z:=.i) h.hn (by decide) h.hi
    intro i
    have u := h.toReady.set .i i.val (by decide) (by decide) (by decide)
    have t := many (z:=.j) u.hn (by decide) (by simp [put,h.hj])
      (fun j => [f (.inr (i,j))])
      (fun j => (hm _ i j (u.set .j j.val (by decide) (by decide) (by decide))
        ⟨by simp [put],by decide,by decide⟩ ⟨by simp [put],by decide,by decide⟩
        (by simp [Same,put])).save le_rfl)
    simpa only [singleton] using t
  simpa only [coordinates,product,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.map_append,List.map_map,Function.comp_def,List.map_flatMap,List.append_assoc] using!
    (row true).joinT ((row false).joinT mat)
end GraphRegularity.Gate.Pack
