import Matrix
namespace ShortcutRAM.Dense
open GreedyShortcuts ChainCoverFlow Pre E Cmd
variable {c : Config} {k : ℕ} {m t u : Mem}
abbrev Region (c : Config) := ℕ → Node c → Node c → Prop
def hit {c : Config} (b : ℕ) (x y : Node c) : Region c :=
  fun d i j => b=d ∧ x=i ∧ y=j
def plus {c : Config} (P Q : Region c) : Region c := fun b x y => P b x y ∨ Q b x y
def wholeRegion {c : Config} (P : Fin c.n → Region c) : Region c := fun b x y => ∃ v, P v b x y
noncomputable def target (c : Config) (k b : ℕ) (x y : Node c) : ℕ := by
  classical
  exact if b = 5 then capacity (graph c) k x y else if markInput x y then 1 else 0

def Paint (c : Config) (k : ℕ) (m t : Mem) (P : Region c) := ∀ b, b=5 ∨ b=6 → ∀ x y,
  (rd t b (addr c x y) = rd m b (addr c x y) ∨ rd t b (addr c x y) = target c k b x y) ∧
  (P b x y → rd t b (addr c x y) = target c k b x y)

variable {P Q : Region c}
theorem Paint.seq (a : Paint c k m t P) (d : Paint c k t u Q) :
    Paint c k m u (plus P Q) := by
  intro b hb x y
  obtain ⟨aa,ab⟩ := a b hb x y
  obtain ⟨da,db⟩ := d b hb x y
  constructor
  · rcases da with h|h
    · rw [h];exact aa
    exact Or.inr h
  · rintro (p|q)
    · exact da.elim (fun eq => eq.trans (ab p)) id
    exact db q

theorem Paint.reg (a : Paint c k m t P) (r z : ℕ) : Paint c k m (setReg c t r z) P := by
  intro b hb x y
  unfold setReg
  rw [read_other (by rcases hb with rfl|rfl <;> decide : 0%256 ≠ b%256)]
  exact a b hb x y

theorem Paint.weaken (a : Paint c k m t P) (h : ∀ b x y, Q b x y → P b x y) :
    Paint c k m t Q := fun b hb x y =>
  ⟨(a b hb x y).1,fun e => (a b hb x y).2 (h b x y e)⟩

theorem single (hn : 8 ≤ c.n) {b : ℕ} (hb : b=5 ∨ b=6)
    {a d val : E} {x y : Node c} (ax : a.eval c m = loc x) (dy : d.eval c m = loc y)
    (e : val.eval c m = target c k b x y) :
    Paint c k m (act c (store b (arc a d) val) m) (hit b x y) := by
  intro f hf i j
  have eq : b%256=f%256 ↔ b=f := by rcases hb with rfl|rfl <;> rcases hf with rfl|rfl <;> decide
  simp only [store_act,read_write,arc_eval hn ax dy,address_ok c hn,eq,addr_inj,eval_word]
  rw [e]
  split
  · rename_i h
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact ⟨Or.inr rfl,fun _ => rfl⟩
  · rename_i h
    exact ⟨Or.inl rfl,fun bad => False.elim (h bad)⟩

theorem scan (r : ℕ) (cmd : E → Cmd) (I : Mem → Prop) (p : Fin c.n → Region c)
    (init : I m)
    (step : ∀ (v : Fin c.n) s, I s →
      let y := setReg c s r v.val
      let z := act c (cmd (ShortcutRAM.r r)) y
      I z ∧ Paint c k y z (p v)) :
    Paint c k m (act c (each r cmd) m) (wholeRegion p) := by
  let soFar (i : ℕ) : Region c := fun b x y => ∃ v : Fin c.n, v.val < i ∧ p v b x y
  have inv : I (act c (each r cmd) m) ∧ Paint c k m (act c (each r cmd) m) (soFar c.n) := by
    apply each_inv (space c) r cmd (fun i s => I s ∧ Paint c k m s (soFar i))
    · exact ⟨init,fun _ _ _ _ => ⟨Or.inl rfl,by simp [soFar]⟩⟩
    intro i hi s h
    obtain ⟨h1,h2⟩ := step ⟨i,hi⟩ s h.1
    have ext := (h.2.reg r i).seq h2
    refine ⟨h1,ext.weaken ?_⟩
    rintro b x y ⟨v,hv,e⟩
    by_cases a : v.val=i
    · have he : v=⟨i,hi⟩ := Fin.ext a
      subst v;exact Or.inr e
    exact Or.inl ⟨v,by omega,e⟩
  apply inv.2.weaken
  rintro b x y ⟨v,h⟩
  exact ⟨v,v.isLt,h⟩
end ShortcutRAM.Dense
