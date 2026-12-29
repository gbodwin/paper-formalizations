import SubsetFT.Repair34
namespace SubsetFT.LongEscape
open Rect Transfer
abbrev N (l k : Nat) := l+k+2
abbrev V (l k : Nat) := Fin (N l k)
def node (l k i : Nat) : V l k := ⟨i % N l k,Nat.mod_lt _ (Nat.succ_pos _)⟩
variable {l k a b d : Nat} {v : V l k} {H : Rel (N l k)}
theorem val (h : a ≤ l+k+1) : (node l k a).val = a := Nat.mod_eq_of_lt (by unfold N;omega)
theorem inj (ha : a ≤ l+k+1) (hb : b ≤ l+k+1) (eq : node l k a = node l k b) : a = b := by
  rw [← val ha,← val hb,eq]

inductive arc (l k : Nat) : Rel (N l k)
| trunk (i : Nat) (h : i < l) : arc l k (node l k i) (node l k (i+1))
| enter : arc l k (node l k 0) (node l k (l+1))
| outer (i : Nat) (h : i < k) : arc l k (node l k (l+1+i)) (node l k (l+1+(i+1)))
| exit : arc l k (node l k (l+1+k)) (node l k 3)

abbrev fail (l k : Nat) := cut (arc l k) (.vertex (node l k 2))

def run (H : Rel (N l k)) (a : Nat) :=
  ∀ i, i < a → H (node l k i) (node l k (i+1))
def side (H : Rel (N l k)) (b : Nat) :=
  H (node l k 0) (node l k (l+1)) ∧
  ∀ i, i < b → H (node l k (l+1+i)) (node l k (l+1+(i+1)))
def state (H : Rel (N l k)) (v : V l k) (d : Nat) :=
  (v.val ≤ l ∧ ((d = v.val ∧ run H v.val) ∨
    (3 ≤ v.val ∧ d+1 = k+v.val ∧ side H k ∧ H (node l k (l+1+k)) (node l k 3)))) ∨
  (l+1 ≤ v.val ∧ d+l = v.val ∧ side H (v.val-(l+1)))

theorem classify (hl : 3 ≤ l) (sub : Sub H (arc l k))
    (q : Walk H (unit _) (node l k 0) v d) : state H v d := by
  induction q with
  | nil => simp [state,run,val (k:=k) (l:=l) (Nat.zero_le _)]
  | @step x y m _ e ih =>
    unfold state unit at *
    cases sub e with
    | trunk i h =>
      rw [val (by omega)] at ih ⊢
      rcases ih with ⟨_,⟨eq,r⟩|⟨lo,eq,g⟩⟩|f
      · refine .inl ⟨h,.inl ⟨by omega,?_⟩⟩
        intro j hj
        by_cases lt : j < i
        · exact r j lt
        have : j = i := by omega
        rwa [this]
      · exact .inl ⟨h,.inr ⟨by omega,by omega,g⟩⟩
      omega
    | enter =>
      rw [val (by omega)] at ih ⊢
      exact .inr ⟨by omega,by omega,e,by intro i hi;omega⟩
    | outer i h =>
      rw [val (by omega)] at ih ⊢
      obtain ⟨_,eq,g,f⟩ := ih.resolve_left (by omega)
      refine .inr ⟨by omega,by omega,g,?_⟩
      intro j hj
      by_cases lt : j < i
      · exact f j (by omega)
      have : j = i := by omega
      rwa [this]
    | exit =>
      rw [val (by omega)] at ih ⊢
      obtain ⟨_,eq,g⟩ := ih.resolve_left (by omega)
      rw [Nat.add_sub_cancel_left] at g
      exact .inl ⟨hl,.inr ⟨by omega,by omega,g,e⟩⟩

theorem spine (hl : 3 ≤ l) (hk : 2 ≤ k) (h : a ≤ l) :
    Best (arc l k) (unit _) (node l k 0) (node l k a) a := by
  refine ⟨?_,?_⟩
  · simpa using Code.chain (H:=arc l k) (j:=0) (s:=node l k 0) (d:=0) (node l k)
      .nil (Nat.zero_le a) (fun i _ hi => .trunk i (by omega))
  intro d q
  have r := classify hl (fun _ _ z => z) q
  unfold state at r
  rw [val (by omega)] at r
  omega

theorem outside (hl : 3 ≤ l) (sub : Sub H (fail l k))
    (q : Walk H (unit _) (node l k 0) (node l k 3) d) :
    d = k+2 ∧ side H k ∧ H (node l k (l+1+k)) (node l k 3) := by
  have a := classify hl (fun _ _ e => (sub e).1) q
  unfold state at a
  rw [val (by omega)] at a
  have bad : ¬run H 3 := fun f => (sub (f 1 (by decide))).2.2 rfl
  obtain ⟨_,eq,b⟩ := (a.resolve_right (by omega)).2.resolve_left (fun g => bad g.2)
  exact ⟨by omega,b⟩

theorem bypass (hl : 3 ≤ l) (k : Nat) :
    Best (fail l k) (unit _) (node l k 0) (node l k 3) (k+2) := by
  have avoid : ∀ i, i ≤ l+k+1 → i ≠ 2 → node l k i ≠ node l k 2 :=
    fun _ hi ne e => ne (inj hi (by omega) e)
  have enter : fail l k (node l k 0) (node l k (l+1)) :=
    ⟨arc.enter,avoid _ (by omega) (by omega),avoid _ (by omega) (by omega)⟩
  have exit : fail l k (node l k (l+1+k)) (node l k 3) :=
    ⟨arc.exit,avoid _ (by omega) (by omega),avoid _ (by omega) (by omega)⟩
  have q := Code.chain (j:=0) (s:=node l k 0) (H:=fail l k) (d:=1)
    (fun i => node l k (l+1+i)) (.step .nil enter) (Nat.zero_le k) (fun i _ h =>
      ⟨arc.outer _ h,avoid _ (by omega) (by omega),avoid _ (by omega) (by omega)⟩)
  rw [show k+2 = 1+(k-0)+1 by omega]
  exact ⟨.step q exit,fun _ r => by have := (outside hl (fun _ _ e => e) r).1;omega⟩
end SubsetFT.LongEscape
