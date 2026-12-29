import AddrAccess
namespace GraphRegularity.Gate.Addr
open Machine
variable {n w k : ℕ} {r : Bank} {e : Env} {P : Occ.Part (Fin n)} {a b : Cmd}
def choose (x y : Reg) (a b : Cmd) :=
  (scale x ⋉ .add x .ptr ⋉ .add y .ptr) ⋉ .branch a b
def chooseTime (n k : ℕ) :=
  let m := n*(n+1)+n
  (scaleTime n n+(addCost n+addCost n+1)+1)+(m+1+(m+1)+(k+1)+1)+1

theorem chooseT {u v : Reg} {i j : Fin n} {x y : Expr}
    (h : Ready n r) (hg : e.grid = eqGrid P) (f : Ref r u i) (g : Ref r v j)
    (ha : Builds r e w a k x) (hb : Builds r e w b k y) :
    Builds r e w (choose u v a b) (chooseTime n k) (if P.f i = P.f j then x else y) := by
  intro s
  have m := ((scaled r u f.ok f.free h.ht).seq ((plus r u f.ok).seq (plus r v g.ok))) e s 0
  rw [f.val,g.val,h.hn,zero_add,show put r .ptr 0 = r by
    rw [← h.hp]; exact Function.update_eq_self _ _,
    show i.val*n+(i.val+j.val) = i.val*(n+1)+j.val by ring] at m
  obtain ⟨l,t,hg',hl⟩ := (gridAt P i j).prefix
  rw [hg'] at hg
  have z := branchT r e s h.hp hg a b (k := k)
    (s' := Program.code w (if P.f i = P.f j then x else y) ++ s)
    (by by_cases q : P.f i = P.f j
        · simpa only [q,decide_true,↓reduceIte] using ha s
        · simpa only [q,decide_false,Bool.false_eq_true,↓reduceIte] using hb s)
  rw [hl] at z
  apply (m.seq z).mono
  unfold chooseTime scaleTime loopTime addCost
  dsimp only
  gcongr <;> omega

structure Loop (n : ℕ) (r : Bank) : Prop extends Ready n r where
  hi : r .i = 0
  hj : r .j = 0

theorem doubleT {d : Data n} (h : Loop n r) (hm : e.mem = table w (cells d))
    (f : Fin n → Fin n → Expr)
    (g : ∀ (t : Bank) (i j : Fin n), Ready n t → Ref t .i i → Ref t .j j →
      (∀ z, z ≠ Reg.i → z ≠ Reg.j → t z = r z) → Builds t e w a k (f i j)) :
    Builds r e w (total .i zero (total .j zero a))
      (sumTime n (cap n w) (sumTime n (cap n w) k)) (collect fun i => collect (f i)) := by
  apply totalT .i h.hn (by decide) h.hi (zeroT h.toReady hm)
  intro i
  have s := h.toReady.set .i i.val (by decide) (by decide) (by decide)
  apply totalT .j s.hn (by decide) (by simp [put,h.hj]) (zeroT s hm)
  intro j
  exact g _ i j (s.set .j j.val (by decide) (by decide) (by decide))
    ⟨by simp [put],by decide,by decide⟩ ⟨by simp [put],by decide,by decide⟩
    (by intro z u v; simp [put,u,v])
end GraphRegularity.Gate.Addr
