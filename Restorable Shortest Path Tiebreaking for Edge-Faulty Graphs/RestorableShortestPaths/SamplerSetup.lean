import RestorableShortestPaths.SamplingChecks

/-! Precision setup without unit-cost arithmetic on unbounded numbers.
Masks are unary streams of identical symbols. The tick component instruments
primitive visits and writes; it is erased from the data returned by the
constructor. A clipped binary decoder handles arbitrarily large encoded f. -/
namespace RestorableShortestPaths.SamplerSetup
open Binary Randomized

abbrev Mask := List Unit

/-- One transition per consumed item plus the end-marker transition. -/
def clipPrefix {α β : Type} : List α → List β → List β × Nat
  | [], _ => ([],1)
  | _::_, [] => ([],1)
  | _::xs, y::ys => let v := clipPrefix xs ys; (y::v.1,v.2+1)

def copyAppend {α : Type} : List α → List α → List α × Nat
  | [], ys => (ys,1)
  | x::xs, ys => let v := copyAppend xs ys; (x::v.1,v.2+1)

theorem append_spec {α : Type} (xs ys : List α) :
    copyAppend xs ys = (xs++ys,xs.length+1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [copyAppend, ih, Nat.add_assoc]

theorem prefix_spec {α β : Type} (xs : List α) (ys : List β) :
    (clipPrefix xs ys).1 = ys.take xs.length ∧ (clipPrefix xs ys).2 = min xs.length ys.length + 1 := by
  induction xs generalizing ys with
  | nil => simp [clipPrefix]
  | cons x xs ih =>
    cases ys with
    | nil => simp [clipPrefix]
    | cons y ys =>
      obtain ⟨h,k⟩ := ih ys
      simp [clipPrefix,h,k,Nat.succ_min_succ]

/-- Expand a binary parameter on a bounded unary tape; this never allocates
a unary list proportional to the possibly huge *uncapped* parameter. -/
def clipped (cap : Mask) : Bits → Mask × Nat
  | [] => ([],1)
  | b::bs =>
    let v := clipped cap bs
    let z := copyAppend v.1 v.1
    let r := clipPrefix cap (if b then ()::z.1 else z.1)
    (r.1,v.2+z.2+r.2+1)

theorem clipped_spec (cap : Mask) (bs : Bits) :
    (clipped cap bs).1.length = min cap.length (value bs) ∧
    (clipped cap bs).2 ≤ 1+bs.length*(2*cap.length+3) := by
  induction bs with
  | nil => simp [clipped,value]
  | cons b bs ih =>
    rcases ih with ⟨hv,ht⟩
    have hz := append_spec (clipped cap bs).1 (clipped cap bs).1
    cases b <;> simp only [clipped,hz,Bool.false_eq_true,ite_false,ite_true]
    all_goals
      rw [(prefix_spec ..).1, (prefix_spec ..).2]
      simp only [List.length_take, List.length_append, List.length_cons, hv,
        value,Bool.toNat_false,Bool.toNat_true]
      rw [Nat.succ_mul bs.length (2*cap.length+3)]
      constructor <;> omega

/-- The template is copied once per cell in the repetition count. -/
def repeatMask : Mask → Mask → Mask × Nat
  | [],_ => ([],1)
  | _::xs,ys =>
    let tail := repeatMask xs ys
    let out := copyAppend ys tail.1
    (out.1,tail.2+out.2+1)

theorem repeat_spec (xs ys : Mask) :
    (repeatMask xs ys).1.length = xs.length*ys.length ∧
    (repeatMask xs ys).2 = 1+xs.length*(ys.length+2) := by
  induction xs with
  | nil => simp [repeatMask]
  | cons x xs ih =>
    simp only [repeatMask,append_spec,List.length_cons,List.length_append,ih.1,ih.2,Nat.succ_mul]
    constructor <;> omega

/-- Header fields n,m supply their canonical binary widths. An input edge-list
pass supplies one tick mark per record in cap. 'extra' is the fixed confidence
constant c in unary. All stages operate on streams of symbols. -/
def setup (nWidth mWidth cap extra : Mask) (fBits : Bits) : (Mask × Mask) × Nat :=
  let v := clipped cap fBits
  let twice := copyAppend v.1 v.1
  let coef := copyAppend twice.1 (()::()::()::()::extra)
  let prod := repeatMask coef.1 nWidth
  let draw := ()::prod.1
  let shift := copyAppend draw (()::mWidth)
  ((draw,shift.1), v.2+twice.2+coef.2+prod.2+shift.2+8)

theorem setup_widths (nWidth mWidth cap extra : Mask) (fBits : Bits) :
    let F := min cap.length (value fBits)
    let b := 1+(2*F+4+extra.length)*nWidth.length
    (setup nWidth mWidth cap extra fBits).1.1.length = b ∧
    (setup nWidth mWidth cap extra fBits).1.2.length = b + mWidth.length + 1 := by
  simp only [setup,append_spec,List.length_cons,List.length_append,(repeat_spec ..).1,
    (clipped_spec ..).1]
  constructor <;> ring

theorem setup_time (nWidth mWidth cap extra : Mask) (fBits : Bits) :
    (setup nWidth mWidth cap extra fBits).2 ≤
      20 + fBits.length*(2*cap.length+3) + 3*cap.length +
        (2*cap.length+4+extra.length)*(2*nWidth.length+2) := by
  have hh := (clipped_spec cap fBits).2
  have hmin := Nat.min_le_left cap.length (value fBits)
  unfold setup
  simp only [append_spec,List.length_cons,List.length_append,(repeat_spec ..).1,
    (repeat_spec ..).2,(clipped_spec ..).1]
  nlinarith [Nat.mul_le_mul_right nWidth.length hmin]

/-- Scan an input field once to get a unary width or a unary record count. -/
def marks {α : Type} : List α → Mask × Nat
  | [] => ([],1)
  | _::xs => let p := marks xs; (()::p.1,p.2+1)

theorem marks_spec {α : Type} (xs : List α) :
    (marks xs).1.length = xs.length ∧ (marks xs).2 = xs.length+1 := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih => simp [marks,ih.1,ih.2,Nat.add_assoc]

/-- Consume one fair bit per mask symbol. The second stream component is the
unused suffix. End-of-tape is permitted for totality of the function. -/
def draw : Mask → Bits → (Bits × Bits) × Nat
  | [], tape => (([],tape),1)
  | _::_,[] => (([],[]),1)
  | _::xs,b::bs =>
    let p := draw xs bs
    ((b::p.1.1,p.1.2),p.2+1)

theorem draw_spec (mask : Mask) (block tail : Bits) (h : block.length = mask.length) :
    draw mask (block++tail) = ((block,tail),mask.length+1) := by
  induction mask generalizing block with
  | nil => simp at h; subst block; rfl
  | cons x xs ih =>
    cases block with
    | nil => simp at h
    | cons b bs =>
      simp at h
      simp [draw,ih bs h,Nat.add_assoc]

/-- Consume all endpoint records (every bit is visited) and emit one random
row per record. A two-step record delimiter and output-row delimiter are
charged in addition to the two stream scans. -/
def rows (mask : Mask) : List Bits → Bits → List Bits × Nat
  | [],_ => ([],1)
  | recd::records,tape =>
    let r := draw mask tape
    let tail := rows mask records r.1.2
    (r.1.1::tail.1, (marks recd).2+r.2+tail.2+2)

theorem rows_spec (mask : Mask) (records blocks : List Bits)
    (h : records.length=blocks.length) (hb : ∀ b ∈ blocks, b.length=mask.length) :
    rows mask records blocks.flatten =
      (blocks,1 + payload records + records.length*(mask.length+4)) := by
  induction records generalizing blocks with
  | nil => cases blocks with
    | nil => simp [rows,payload]
    | cons x xs => simp at h
  | cons r rs ih =>
    cases blocks with
    | nil => simp at h
    | cons b bs =>
      simp at h
      obtain ⟨hd,ht⟩ := List.forall_mem_cons.mp hb
      simp only [List.flatten_cons,rows,draw_spec _ _ _ hd,ih bs h ht,(marks_spec r).2,
        payload,List.length_cons,Nat.succ_mul rs.length]
      congr 1
      omega

/-- Write a little-endian binary power of two by one zero per shift digit
followed by a one. -/
def writeDen : Mask → Bits × Nat
  | [] => ([true],1)
  | _::xs => let r := writeDen xs; (false::r.1,r.2+1)

theorem den_spec (mask : Mask) :
    writeDen mask = (powerBits mask.length,mask.length+1) := by
  induction mask with
  | nil => rfl
  | cons x xs ih => simp [writeDen,ih,powerBits,List.replicate_succ,Nat.add_assoc]

/-- Headers for vertex count and edge count carry their ordinary binary
widths. The fault budget is read in little-endian binary. No sorting or
enumeration of fault sets is executed. -/
def run (nHeader mHeader fBits : Bits) (extra : Mask) (records : List Bits) (tape : Bits) :
    Table × Nat :=
  let nw := marks nHeader
  let mw := marks mHeader
  let cap := marks records
  let s := setup nw.1 mw.1 cap.1 extra fBits
  let data := rows s.1.1 records tape
  let den := writeDen s.1.2
  (⟨den.1,data.1⟩,nw.2+mw.2+cap.2+s.2+data.2+den.2+2)

/-- Exact decoded output and an explicit polynomial bit-operation bound.
The cap in precision setup keeps the work polynomial even for long binary
encodings of large f. c is fixed by the requested confidence. -/
theorem run_correct {n m f c : ℕ} (nh mh fb : Bits) (extra : Mask) (rs : List Bits)
    (hn : nh.length = n.log2+1) (hm : mh.length=m.log2+1) (hf : value fb=f)
    (hc : extra.length=c) (hr : rs.length=m)
    (bits : Fin m → Fin (drawBits n m f c) → Bool) :
    let blocks := List.ofFn fun i => List.ofFn (bits i)
    let nw := n.log2+1
    let mw := m.log2+1
    let b := drawBits n m f c
    let d := shiftBits n m f c
    let out := run nh mh fb extra rs blocks.flatten
    out.1 = sampleTable d bits ∧ out.2 ≤
      nw+mw+m+30 + fb.length*(2*m+3) + 3*m +
      (2*m+4+c)*(2*nw+2) + payload rs + m*(b+4) + d := by
  intro blocks nw mw b d out
  let S := setup (marks nh).1 (marks mh).1 (marks rs).1 extra fb
  have hh := setup_widths (marks nh).1 (marks mh).1 (marks rs).1 extra fb
  simp only [(marks_spec _).1,hr,hn,hm,hc,hf] at hh
  have hs : S.1.1.length = b := by simpa [S,b,drawBits,Nat.min_comm] using hh.1
  have hd : S.1.2.length = d := by simpa [S,d,shiftBits,drawBits,Nat.min_comm] using hh.2
  have hlen : rs.length = blocks.length := by simp [blocks,hr]
  have hall : ∀ x ∈ blocks, x.length=S.1.1.length := by simp [blocks,hs,b]
  have hrw := rows_spec S.1.1 rs blocks hlen hall
  have hden := den_spec S.1.2
  have ht := setup_time (marks nh).1 (marks mh).1 (marks rs).1 extra fb
  change S.2 ≤ _ at ht
  simp only [(marks_spec _).1,hn,hr,hc] at ht
  change (run nh mh fb extra rs blocks.flatten).1 = _ ∧ _
  dsimp only [out,run]
  change (⟨(writeDen S.1.2).1,(rows S.1.1 rs blocks.flatten).1⟩ : Table) = _ ∧
    (marks nh).2 + (marks mh).2 + (marks rs).2 + S.2 + (rows S.1.1 rs blocks.flatten).2 +
      (writeDen S.1.2).2 + 2 ≤ _
  rw [hrw,hden,hs,hd,(marks_spec nh).2,(marks_spec mh).2,(marks_spec rs).2,hn,hm,hr]
  refine ⟨rfl,?_⟩
  dsimp only [nw,mw]
  omega

/-- Encode a natural in the given number of little-endian binary places. -/
def lowBits : ℕ → ℕ → Bits
  | 0,_ => []
  | k+1,x => decide (x%2=1) :: lowBits k (x/2)

@[simp] theorem lowBits_length (k x : ℕ) : (lowBits k x).length=k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp [lowBits,ih]

theorem lowBits_value {k x : ℕ} (h : x < 2^k) : value (lowBits k x)=x := by
  induction k generalizing x with
  | zero => simp at h; simp [h,lowBits,value]
  | succ k ih =>
    rw [pow_succ] at h
    simp only [lowBits,value,ih (show x/2 < 2^k by omega)]
    by_cases hbit : x%2=1 <;> simp [hbit] <;> omega

def header (x : ℕ) : Bits := lowBits (x.log2+1) x

@[simp] theorem header_value (x : ℕ) : value (header x)=x := lowBits_value Nat.lt_log2_self

/-- The concrete randomized machine on the serialized graph presentation.
The tape space is uniform over all m-by-b fair-bit matrices. The output
satisfies the finite failure-count bound; the bit-field and operating-time
claims apply on every tape, including unsuccessful ones. -/
theorem corollary22 {n f c : ℕ} (H : SimpleGraph (Fin n)) [Fintype H.edgeSet]
    (E : Route (Fin n)) (hE : Presentation (Graph.ofSimpleGraph H) E)
    (hn : 2 ≤ n) (hf : 1 ≤ f) :
    let nh := header n
    let mh := header E.length
    let fb := header f
    let extra := List.replicate c ()
    let rs := records vertexCode E
    let m := E.length
    let b := drawBits n m f c
    let d := shiftBits n m f c
    let tape := fun (coin : Fin m → Fin b → Bool) => (List.ofFn fun i => List.ofFn (coin i)).flatten
    let out := fun coin => run nh mh fb extra rs (tape coin)
    let noise := fun coin => normalize (value (out coin).1.den) ((out coin).1.eval E)
    let bad := fun coin => ¬ATW (Graph.ofSimpleGraph H) f (1:ℝ) (noise coin)
    (∀ [DecidablePred bad], (Finset.univ.filter bad).card * n^c ≤ (2^b)^m) ∧
    ∀ coin, (tape coin).length = m*b ∧
      (out coin).2 ≤ (n.log2+1)+(m.log2+1)+m+30 + fb.length*(2*m+3) + 3*m +
        (2*m+4+c)*(2*(n.log2+1)+2) + payload rs + m*(b+4) + d ∧
      0 < value (out coin).1.den ∧
      ∀ a ∈ E, ∃ z, (a,z) ∈ E.zip (out coin).1.nums ∧
        1 + z.length + (out coin).1.den.length ≤ (40+4*c)*f*n.log2 ∧
        noise coin a = (value z : ℝ)/(value (out coin).1.den : ℝ) ∧ noise coin a.swap = -noise coin a := by
  intro nh mh fb extra rs m b d tape out noise bad
  have nw : nh.length=n.log2+1 := lowBits_length ..
  have mw : mh.length=m.log2+1 := lowBits_length ..
  have fv : value fb = f := header_value f
  have ce : extra.length = c := List.length_replicate
  have re : rs.length=E.length := by simp [rs,records]
  have spec (coin : Fin m → Fin b → Bool) := run_correct nh mh fb extra rs nw mw fv ce re coin
  have eqn (coin : Fin m → Fin b → Bool) : (out coin).1 = sampleTable d coin := (spec coin).1
  constructor
  · intro _
    classical
    have heq : bad = fun coin => ¬ ATW (Graph.ofSimpleGraph H) f (1:ℝ)
        (normalize (value (sampleTable d coin).den) ((sampleTable d coin).eval E)) := by
      funext coin
      simp only [bad,noise,eqn]
    simpa only [heq] using cor22_graph (f := f) (c := c) H E hE hn
  · intro coin
    refine ⟨?_,(spec coin).2,?_⟩
    · simp [tape,List.length_flatten,Function.comp_def,List.ofFn_const]
    · simpa only [noise,eqn] using SamplingChecks.emitted_field H E hE hn hf coin

end RestorableShortestPaths.SamplerSetup
