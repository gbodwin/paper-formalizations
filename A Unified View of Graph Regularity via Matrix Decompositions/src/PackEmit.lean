import RankScan
namespace GraphRegularity.Gate.Pack
open Addr Machine PositiveSelector NotesBridge SelectorRun Cost
variable {n b w k l : ℕ} {A : QMat n} {d : Fin n → ℕ} {r : Bank} {a c : Cmd}
def grid (n : ℕ) := eqGrid (Occ.discrete (Equiv.refl (Fin n)))
def mem (A : QMat n) (d : Fin n → ℕ) (w : ℕ) := memory w (Rank.data A d)
def env (A : QMat n) (d : Fin n → ℕ) (w : ℕ) (u : Store) : Env :=
  ⟨mem A d w,grid n,u⟩
def Emit (A : QMat n) (d : Fin n → ℕ) (w : ℕ) (r : Bank) (a : Cmd) (k : ℕ) (x : List ℚ) :=
  ∀ u : Store, Runs a k r (env A d w u) [] r (env A d w (table w x ++ u)) []
def join (a c : Cmd) := c ⋉ a
def both (k l : ℕ) := l+k+1
variable {x y : List ℚ}
theorem Emit.joinT (p : Emit A d w r a k x) (q : Emit A d w r c l y) :
    Emit A d w r (join a c) (both k l) (x++y) := by
  intro u
  rw [show table w (x++y) = table w x ++ table w y by simp [table],List.append_assoc]
  exact (q u).seq (p _)
theorem Emit.mono (p : Emit A d w r a k x) (h : k ≤ l) : Emit A d w r a l x :=
  fun u => (p u).mono h
theorem many {z : Reg} (hn : r .size = n) (hz : z ≠ .size) (hr : r z = 0)
    (f : Fin n → List ℚ) (h : ∀ i : Fin n, Emit A d w (put r z i.val) a k (f i)) :
    Emit A d w r (each z a) (eachTime n k) ((List.finRange n).flatMap f) := by
  intro u
  have t := batch (a:=a) (e:=env A d w u) (k:=k) z hn hz hr (fun i => table w (f i))
    (fun i s => h i (s++u))
  have eq : table w ((List.finRange n).flatMap f) = (pieces fun i => table w (f i)).flatten := by
    simp only [pieces,table,List.flatMap_def,List.map_flatten,List.flatten_flatten,List.map_map,
      Function.comp_def]
  rw [eq]
  exact t

def Wd (n b : ℕ) := Rank.precision n b
def limit (n w : ℕ) := binTime (cap n w) (cap n w)
def time (n w : ℕ) := chooseTime n (chooseTime n (limit n w))
def slot (n b : ℕ) := time n (Wd n b)+saveTime (Wd n b) (Rank.ops n)+1
def Atom (A : QMat n) (d : Fin n → ℕ) (b : ℕ) (r : Bank) (a : Cmd) (k : ℕ) (x : ℚ) :=
  ∀ u : Store, ∃ v : Expr, Builds r (env A d (Wd n b) u) (Wd n b) a k v ∧
    WL.Valid b (Rank.ops n) v ∧ v.value = x
variable {p q : ℚ}
theorem Atom.mono (h : Atom A d b r a k p) (u : k ≤ l) : Atom A d b r a l p := by
  intro s
  obtain ⟨v,f,g,t⟩ := h s
  exact ⟨v,f.mono u,g,t⟩
theorem Atom.save (h : Atom A d b r a k p) (u : k ≤ time n (Wd n b)) :
    Emit A d (Wd n b) r (a ⋉ .save) (slot n b) [p] := by
  intro s
  obtain ⟨v,f,g,rfl⟩ := h.mono u s
  have t := commit f g.1 g.2
  simpa only [table,List.flatMap_cons,List.flatMap_nil,List.append_nil] using! t
theorem Atom.cond {i j : Fin n} {z t : Reg} (hr : Ready n r)
    (f : Ref r z i) (g : Ref r t j) (h : Atom A d b r a k p) (u : Atom A d b r c k q) :
    Atom A d b r (choose z t a c) (chooseTime n k) (if i = j then p else q) := by
  intro s
  obtain ⟨x,v,xh,rfl⟩ := h s
  obtain ⟨y,w,yh,rfl⟩ := u s
  have l := chooseT (P:=Occ.discrete (Equiv.refl (Fin n))) hr rfl f g v w
  change Builds _ _ _ _ _ (if i = j then x else y) at l
  refine ⟨_,l,?_⟩
  split
  · exact ⟨xh,rfl⟩
  · exact ⟨yh,rfl⟩
end GraphRegularity.Gate.Pack
