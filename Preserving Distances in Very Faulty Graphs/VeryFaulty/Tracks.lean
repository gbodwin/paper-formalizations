import VeryFaulty.Corridor

namespace VeryFaulty.Unit.Tracks
open Corridor Sum

/-- A family of layered routes. The rank seen by a fixed demand is
nonincreasing on every step. A step from rank one to rank one must use
the designated direction. -/
structure System (S P A : Type) (h : ℕ) where
  start : S → P
  pos : S → A → Fin (h+1) → P
  initial : ∀ s a, pos s a 0 = start s
  inj : ∀ a i, Function.Injective (fun s => pos s a i)
  rank : S → A → Fin (h+1) → P → ℕ
  exact_pos : ∀ s a i p, rank s a i p = 1 ↔ p = pos s a i
  down : ∀ s a t b (i : Fin h),
    rank s a i.succ (pos t b i.succ) ≤ rank s a i.castSucc (pos t b i.castSucc)
  unique : ∀ s a t b (i : Fin h),
    rank s a i.castSucc (pos t b i.castSucc) = 1 →
    rank s a i.succ (pos t b i.succ) = 1 → b = a

variable {S P A C : Type} {h : ℕ}
abbrev RouteId (S A C : Type) := C × S × S × A × A
abbrev Pad (P A C : Type) (h : ℕ) := C × Fin h × P × P × A
abbrev Site (P A C : Type) (h : ℕ) :=
  (C × Fin (h+1) × P × P) ⊕ Pad P A C h ⊕ Pad P A C h
abbrev Lane (S P A C : Type) (h : ℕ) := Bool × C × Fin h × S × P × A
abbrev hub (c : C) (i : Fin (h+1)) (p q : P) : Site P A C h := inl (c,i,p,q)
abbrev arrive (c : C) (i : Fin h) (p q : P) (a : A) : Site P A C h :=
  inr (inl (c,i,p,q,a))
abbrev leave (c : C) (i : Fin h) (p q : P) (b : A) : Site P A C h :=
  inr (inr (c,i,p,q,b))

variable (T : System S P A h) (c₀ : C)
def copyAt (c : C) (i : Fin (h+1)) := if i.val = 0 then c₀ else c

def src : Lane S P A C h → Site P A C h
  | (false,c,i,s,q,a) => hub (copyAt c₀ c i.castSucc) i.castSucc (T.pos s a i.castSucc) q
  | (true,c,i,t,p,b) => leave c i p (T.pos t b i.castSucc) b

def dst : Lane S P A C h → Site P A C h
  | (false,c,i,s,q,a) => arrive c i (T.pos s a i.succ) q a
  | (true,c,i,t,p,b) => hub c i.succ p (T.pos t b i.succ)

def turn (z : RouteId S A C → Bool) : Site P A C h → Site P A C h → Prop
  | inr (inl (c,i,p,q,a)),inr (inr (c',i',p',q',b)) =>
    c = c' ∧ i = i' ∧ p = p' ∧ q = q' ∧
    ∃ s t, p = T.pos s a i.succ ∧ q = T.pos t b i.castSucc ∧ z (c,s,t,a,b) = true
  | _,_ => False

def links (z : RouteId S A C → Bool) : Links (Site P A C h) (Lane S P A C h) :=
  ⟨src T c₀,dst T,fun _ => True,turn T z⟩

abbrev V (S P A C : Type) (h : ℕ) := Node (Site P A C h) (Lane S P A C h) h
abbrev X (s : S × S) : V S P A C h :=
  inl (hub c₀ 0 (T.start s.1) (T.start s.2))
abbrev Y (v : C × P × P) : V S P A C h :=
  inl (hub v.1 (Fin.last h) v.2.1 v.2.2)
def x (r : RouteId S A C) := (r.2.1,r.2.2.1)
def y : RouteId S A C → C × P × P
  | (c,s,t,a,b) => (c,T.pos s a (Fin.last h),T.pos t b (Fin.last h))

variable [Fintype S] [Fintype P] [Fintype A] [Fintype C]
noncomputable def G (z : RouteId S A C → Bool) : Edges (V S P A C h) :=
  graph (links T c₀ z) h

theorem clean (z : RouteId S A C → Bool) : Clean (G T c₀ z) := by
  apply Corridor.clean
  · rintro (_|_|_) (_|_|_) a b <;> simp only [links,turn] at a b
  · rintro ⟨_|_,c,i,s,p,a⟩ _ <;> simp [links,src,dst,hub,arrive,leave]

def length (h : ℕ) := h*(2*(h+1)+1)
theorem route (hh : 0 < h) (z : RouteId S A C → Bool)
    (c : C) (s t : S) (a b : A) (hz : z (c,s,t,a,b) = true) :
    Walk (G T c₀ z) one (X T c₀ (s,t)) (Y (y T (c,s,t,a,b))) (length h) := by
  have reach (i : Fin (h+1)) :
      Walk (G T c₀ z) one (X T c₀ (s,t))
        (inl (hub (copyAt c₀ c i) i (T.pos s a i) (T.pos t b i))) (i.val*(2*(h+1)+1)) := by
    induction i using Fin.induction with
    | zero => simp only [copyAt,Fin.val_zero,ite_true,T.initial,zero_mul]; exact .nil
    | succ i ih =>
      let l : Lane S P A C h := (false,c,i,s,T.pos t b i.castSucc,a)
      let r : Lane S P A C h := (true,c,i,t,T.pos s a i.succ,b)
      let K := links T c₀ z
      have gate : (inl (K.dst l),inl (K.src r)) ∈ graph K h :=
        (mem K).mpr ⟨rfl,rfl,rfl,rfl,s,t,rfl,rfl,hz⟩
      have p := ((ih.append (along K hh l trivial)).forward gate).append (along K hh r trivial)
      have eq : copyAt c₀ c i.succ = c := by simp [copyAt]
      rw [eq,Fin.val_succ,show (i.val+1)*(2*(h+1)+1) =
        i.val*(2*(h+1)+1)+(h+1)+1+(h+1) by ring]
      exact p
  have r := reach (Fin.last h)
  rw [show copyAt c₀ c (Fin.last h) = c by simp [copyAt,hh.ne']] at r
  exact r
end VeryFaulty.Unit.Tracks
