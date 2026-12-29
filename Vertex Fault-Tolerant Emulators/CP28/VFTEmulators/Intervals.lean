import VFTEmulators.Supplement

namespace VFTEmulators.Inter
open Finset Live
open scoped Classical
noncomputable section
variable {V B : Type} [DecidableEq V] [DecidableEq B]
  {S : Graph V} {k : ℕ}

structure View (B : Type) (S : Graph V) (k : ℕ) where
  G : Graph B
  π : B → V
  rank : Sym2 B → ℕ
  F : Sym2 B → Finset V
  inj : Set.InjOn rank ↑G
  inc : ∀ e ∈ G, projectEdge π e ∈ S
  unique : Set.InjOn (projectEdge π) ↑G

abbrev Word (B : Type) := List (Sym2 B)
variable (D : View B S k)
  {K : Word B → Prop} {u j : ℕ} {p l r : Word B} {e : Sym2 B}

def Seg (K : Word B → Prop) (u : ℕ) (p : Word B) :=
  ∃ l r, r.length = u ∧ SALA D.G D.π D.rank D.F k (l ++ p ++ r) ∧ K (l ++ p ++ r)

def Base (u : ℕ) (p : Word B) := Seg D (fun _ => True) u p

theorem forget (h : Seg D K u p) : Base D u p := by
  obtain ⟨l,r,a,b,_⟩ := h
  exact ⟨l,r,a,b,trivial⟩

theorem cut (h : Seg D K u (l ++ e::r)) :
    Seg D K (u+r.length+1) l ∧ Seg D K u r := by
  obtain ⟨x,y,rfl,a,b⟩ := h
  exact ⟨⟨x,e::r++y,by simp;omega,by simpa using a,by simpa using b⟩,
    ⟨x++l++[e],y,rfl,by simpa using a,by simpa using b⟩⟩

theorem info (h : Seg D K u p) :
    u+p.length ≤ k ∧ p.Nodup ∧ (∀ a ∈ p, a ∈ D.G) ∧
    (∀ a ∈ p, Disjoint (support D.π p) (D.F a)) ∧
    ∀ x a b y, p = x ++ a::b::y → compares (y.length+u+2) (D.rank b) (D.rank a) := by
  obtain ⟨l,r,rfl,⟨⟨z,x,t⟩,_,av⟩,_⟩ := h
  have pc : p <:+: l ++ p ++ r := ⟨l,r,rfl⟩
  obtain ⟨len,nd,_,inside,_⟩ := alternating_info t
  simp only [List.length_append] at len
  refine ⟨by omega,nd.sublist pc.sublist,fun a m => inside _ (pc.subset m),
    fun a m => (av _ (pc.subset m)).mono_left (support_mono _ pc.subset),?_⟩
  intro x a b y eq
  simpa only [List.length_append] using alternating_zig t (l++x) a b (y++r) (by simp [eq])

def Top (p : Word B) (e : Sym2 B) := e ∈ p ∧ ∀ a ∈ p, D.rank a ≤ D.rank e

theorem peak (h : Seg D K u (l ++ e::r))
    (top : Top D (l ++ e::r) e) (big : 2 ≤ (l ++ e::r).length) :
    (u+r.length)%2 = 1 := by
  have z := (info D h).2.2.2.2
  cases r with
  | cons a r =>
    have step := z l e a r rfl
    have le := top.2 a (by simp)
    unfold compares at step
    rw [List.length_cons]
    split at step <;> omega
  | nil =>
    cases l using List.reverseRecOn with
    | nil => simp at big
    | append_singleton q a =>
      have step := z q a e [] (by simp)
      have le := top.2 a (by simp)
      simp only [compares,List.length_nil] at *
      split at step <;> omega

omit [DecidableEq V] in
theorem maximum (p : Word B) (ne : p ≠ []) : ∃ a, Top D p a := by
  have h : p.toFinset.Nonempty := by cases p <;> simp_all
  obtain ⟨e,m,t⟩ := p.toFinset.exists_max_image D.rank h
  exact ⟨e,List.mem_toFinset.mp m,fun a ha => t _ (List.mem_toFinset.mpr ha)⟩

def role (i : ℕ) := decide (i%2 = 1)
abbrev Tag (S : Graph V) (k : ℕ) := Record.Label S k

def marks (u : ℕ) (p : Word B) := univ.filter (fun a : Tag S k =>
  ∃ l e r, p = l ++ e::r ∧ e ∈ D.G ∧ projectEdge D.π e = a.2.1.val ∧
    a.1.val = u+r.length ∧ a.2.2 = role a.1.val)

omit [DecidableEq V] [DecidableEq B] in
theorem occurrence {a : Tag S k} (h : a ∈ marks D u p) :
    ∃ l e r, p = l ++ e::r ∧ e ∈ D.G ∧ projectEdge D.π e = a.2.1.val ∧
      a.1.val = u+r.length ∧ a.2.2 = role a.1.val :=
  (mem_filter.mp h).2

theorem labelAt (h : Seg D K u (l ++ e::r)) :
    ∃ a ∈ marks D u (l ++ e::r), a.1.val = u+r.length ∧ a.2.1.val = projectEdge D.π e := by
  obtain ⟨le,_,inG,_⟩ := info D h
  have m := inG e (by simp)
  rw [List.length_append,List.length_cons] at le
  exact ⟨(⟨u+r.length,by omega⟩,⟨_,D.inc _ m⟩,role (u+r.length)),
    mem_filter.mpr ⟨mem_univ _,l,e,r,rfl,m,rfl,rfl,rfl⟩,rfl,rfl⟩

end
end VFTEmulators.Inter
