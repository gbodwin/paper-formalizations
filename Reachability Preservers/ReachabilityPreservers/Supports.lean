import ReachabilityPreservers.Capacity
namespace ReachabilityPreservers.MDGC
open Finset FM
open scoped Classical

theorem split_weight {a b c : ℚ} (ra : 0 ≤ a) (rb : 0 ≤ b) (e : c = a+b) :
    ∃ u, c*clip u = a ∧ c*(1-clip u) = b := by
  by_cases h : c = 0
  · refine ⟨0,?_,?_⟩ <;> rw [h,zero_mul] <;> linarith
  have p : 0 < c := by rw [e] at *; exact lt_of_le_of_ne (add_nonneg ra rb) (Ne.symm h)
  have k : clip (a/c) = a/c := by
    rw [clip,max_eq_right (div_nonneg ra p.le),min_eq_right ((div_le_iff₀ p).mpr (by linarith))]
  have l : c*clip (a/c) = a := by rw [k];field_simp
  exact ⟨_,l,by rw [mul_sub,l];linarith⟩

variable {V : Type*} [LinearOrder V] {p : Expr Addr}

/-- Replace each capped sum with a chosen convex combination of the cap
and the sum. The same endpoint may have different choices at each fork. -/
def support (g : Label V) (k : Rates) (b : ℚ) : Tree V → ℚ
  | .nil => 0
  | .leaf u => if g = u then b else 0
  | .gate _ q t => support g (descend k false) q t
  | .fork l r => (1-clip (k []))*b + clip (k [])*
    (support g (descend k false) b l + support g (descend k true) b r)

theorem load_forms (g : Label V) (t : Tree V) (a : Addr) (h : Aff p) :
    ∃ s, Envelope s (fun x => load g (p x) (fill x a t)) ∧
      ∀ m f, Mix s m f → ∃ k : Rates, ∀ x, f x = m*support g k (p x) (fill x a t) := by
  induction t generalizing a p with
  | nil => exact ⟨_,single (const _),fun _ _ y => ⟨0,y.single⟩⟩
  | leaf u =>
    have b : Aff (fun x => if g = u then p x else 0) := by
      by_cases e : g = u
      · simpa only [e,↓reduceIte] using h
      simp only [e,↓reduceIte];exact const _
    exact ⟨_,single b,fun _ _ y => ⟨0,y.single⟩⟩
  | gate E q t i =>
    obtain ⟨s,l,w⟩ := i (false::a) (coord a)
    refine ⟨s,l,fun m f y => ?_⟩
    obtain ⟨k,e⟩ := w m f y
    exact ⟨combineRates 0 k 0,by simpa only [fill,support,descendL]⟩
  | fork l r i j =>
    obtain ⟨s,e,w⟩ := i (false::a) h
    obtain ⟨u,k,y⟩ := j (true::a) h
    refine ⟨_,(single h).low (e.add k),fun m f v => ?_⟩
    obtain ⟨b,c,B,C,d,hc,z,rwF⟩ := v.split
    obtain ⟨l',r',il,ir,rwC⟩ := hc.pair
    obtain ⟨L,rwL⟩ := w _ _ il
    obtain ⟨R,rwR⟩ := y _ _ ir
    obtain ⟨x,xc,xb⟩ := split_weight hc.nn d.nn (z.trans (add_comm b c))
    refine ⟨combineRates x L R,fun X => ?_⟩
    simp only [rwF,rwC,rwL,rwR,d.single,fill,support,combineNil,descendL,descendR]
    rw [mul_add m,← mul_assoc,xb,← mul_assoc m,xc]
    ring

theorem pair_forms (t : Tree V) (i : V × V) :
    ∃ s, Envelope s (fun x => min (load (false,i.1) 1 (fill x [] t))
        (load (true,i.2) 1 (fill x [] t))) ∧
      ∀ m f, Mix s m f → ∃ (u : ℚ) (k : Bool → Rates), ∀ x,
        f x = m*clip u * support (false,i.1) (k false) 1 (fill x [] t) +
          m*(1-clip u) * support (true,i.2) (k true) 1 (fill x [] t) := by
  obtain ⟨s,e,w⟩ := load_forms (false,i.1) t [] (const 1)
  obtain ⟨v,k,y⟩ := load_forms (true,i.2) t [] (const 1)
  refine ⟨_,e.low k,fun m f h => ?_⟩
  obtain ⟨a,b,A,B,p,q,l,z⟩ := h.split
  obtain ⟨r,ra,rb⟩ := split_weight p.nn q.nn l
  obtain ⟨L,u⟩ := w _ _ p
  obtain ⟨R,d⟩ := y _ _ q
  exact ⟨r,(fun j => if j then R else L),fun x => by simp only [z,u,d,ra,rb,↓reduceIte,Bool.false_eq_true]⟩

def estimate (z : Prices V) (Q : Graph V) (a : Addr) (w : Weight V) (p : ℚ) (t : Tree V) :=
  ∑ i ∈ items Q, w i * support (key i) (fun b => z.pass (b++a) i) p t

theorem normalized_forms (t : Tree V) (Q : Graph V) :
    ∃ s, Envelope s (fun x => funds (fill x [] t) Q + (-1)) ∧
      ∀ m f, Mix s m f → ∃ z : Prices V, z.reward = m ∧
        ∀ x, f x = estimate z Q [] z.initial 1 (fill x [] t) - m := by
  choose r e k using pair_forms t
  obtain ⟨s,h,y⟩ := many Q r _ (fun j _ => e j)
  refine ⟨_,h.add (single (const (-1))),fun m f g => ?_⟩
  obtain ⟨F,B,u,v,l⟩ := g.pair
  obtain ⟨P,a,b⟩ := y _ _ u
  have step (i : V × V) : ∃ (x : ℚ) (d : Bool → Rates), ∀ p, i ∈ Q →
      P i p = m*clip x * support (false,i.1) (d false) 1 (fill p [] t) +
        m*(1-clip x) * support (true,i.2) (d true) 1 (fill p [] t) := by
    by_cases z : i ∈ Q
    · obtain ⟨x,d,r⟩ := k i _ _ (a i z)
      exact ⟨x,d,fun p _ => r p⟩
    exact ⟨0,0,fun _ hp => (z hp).elim⟩
  choose x d rwP using step
  let z : Prices V := ⟨m,x,fun addr i => d i.1 i.2 addr⟩
  refine ⟨z,rfl,fun p => ?_⟩
  rw [l,b,v.single,estimate,split_pair,mul_neg_one,sub_eq_add_neg]
  apply congrArg (· + -m)
  apply sum_congr rfl
  intro i mi
  simpa [key,z,Prices.initial] using rwP i p mi
end ReachabilityPreservers.MDGC
