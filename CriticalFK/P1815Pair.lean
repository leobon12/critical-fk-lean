import CriticalFK.P1815Root

/-! P1815, part 14: **two copies which show the same seeds.** If the callers of two copies agree in a level L of the spot (with equal names), if the patterns of the callers with source in V
are the same, and the pattern of the blue root caller where it matters, then the copies have the same data in V, seen from O (`pair_same`). -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open IGBlueprint hiding Wall Frame
open scoped ENNReal NNReal Classical Topology
namespace CriticalFK.P1815
open P1759 (Spot Base level isPresent callerOf rootTrace rimLength Touches AgreeIn Partner)
open S11
open P1896 (Typ)

/-- What is used of one copy with its seeds. -/
structure Copy (R : Reader) (N : Spot → ℕ → Base → ℕ → ℕ) (a : Spot) (σ : J₀ → ℝ) (w : P1868.Full) : Prop where
  nice : P1550.Nice w
  fits : Fits R N a w.2.1.1
  told : Told R a w.2.1.1 (pts w.2.1.1 (partsOf w).2) σ

/-! ### Readings depend on the levels up to K -/

theorem tread_congr {a : Spot} {π π' : ℕ → Measure Pl} {s s' : ℕ → ℝ} {K : ℕ} (h : ∀ k ≤ K, π k = π' k) (h' : ∀ k ≤ K, s k = s' k) :
    tread pole (tb a) π s K = tread pole (tb a) π' s' K := by
  induction K with
  | zero => unfold tread; rw [h 0 le_rfl, h' 0 le_rfl]
  | succ K ih =>
    unfold tread
    rw [h _ le_rfl, h' _ le_rfl, ih (fun k hk => h k (hk.trans (Nat.le_succ K))) fun k hk => h' k (hk.trans (Nat.le_succ K))]

theorem pread_congr {a : Spot} {π π' : ℕ → Measure Pl} {s s' : ℕ → ℝ} {K : ℕ} (h : ∀ k ≤ K, π k = π' k) (h' : ∀ k ≤ K, s k = s' k) :
    pread pole (sb a) π s K = pread pole (sb a) π' s' K := by
  induction K with
  | zero => unfold pread; rw [h 0 le_rfl, h' 0 le_rfl]
  | succ K ih =>
    unfold pread
    rw [h _ le_rfl, h' _ le_rfl, ih (fun k hk => h k (hk.trans (Nat.le_succ K))) fun k hk => h' k (hk.trans (Nat.le_succ K))]

theorem lens_congr {a : Spot} {b b' : Base} {n m K : ℕ} (h : rimLength b n (level a K) = rimLength b' m (level a K)) {k : ℕ} (hk : k ≤ K) : lens a b n k = lens a b' m k := by
  have e : ∀ (b : Base) (n : ℕ), lens a b n k = (rimLength b n (level a K)).restrict (lev a k) := fun b n => by
    unfold lens
    rw [rim_len, Measure.restrict_restrict (lev_meas a k), inter_eq_self_of_subset_left (show lev a k ⊆ onSphere (level a K) from lev_mono a hk)]
  rw [e, e, h]

section Read
variable {R : Reader} {N : Spot → ℕ → Base → ℕ → ℕ} {a : Spot} {σ : J₀ → ℝ} {w w' : P1868.Full} (C : Copy R N a σ w) (C' : Copy R N a σ w')
include C C'
variable {n m K : ℕ} (hn : isPresent w.2.1.1 n) (hm : isPresent w'.2.1.1 m)

theorem read_root (hl : rimLength w.2.1.1 (R.rt w.2.1.1) (level a K) = rimLength w'.2.1.1 (R.rt w'.2.1.1) (level a K)) (h1 : w.2.2 ∈ lev a K) (h2 : w'.2.2 ∈ lev a K) : w.2.2 = w'.2.2 :=
  ((C.told.root K h1).2.trans (pread_congr (fun _ hk => lens_congr hl hk) fun _ _ => rfl)).trans (C'.told.root K h2).2.symm

include hn hm
theorem read_source (hl : rimLength w.2.1.1 n (level a K) = rimLength w'.2.1.1 m (level a K)) (hN : ∀ k ≤ K, N a k w.2.1.1 n = N a k w'.2.1.1 m)
    (h1 : sourcePoint (P598.alone w.2.1) 0 n ∈ lev a K) (h2 : sourcePoint (P598.alone w'.2.1) 0 m ∈ lev a K) :
    sourcePoint (P598.alone w.2.1) 0 n = sourcePoint (P598.alone w'.2.1) 0 m :=
  ((C.told.src n ((C.fits.pr n).2 hn) K h1).2.trans (pread_congr (fun _ hk => lens_congr hl hk) fun k hk => by rw [C.fits.nm, C'.fits.nm, hN k hk])).trans
    (C'.told.src m ((C'.fits.pr m).2 hm) K h2).2.symm

theorem read_list (hl : rimLength w.2.1.1 n (level a K) = rimLength w'.2.1.1 m (level a K)) (hN : ∀ k ≤ K, N a k w.2.1.1 n = N a k w'.2.1.1 m) :
    sub pole (lev a K) (code fun i => targetPoint (P598.alone w.2.1) 0 n i) = sub pole (lev a K) (code fun i => targetPoint (P598.alone w'.2.1) 0 m i) :=
  ((C.told.tgt n ((C.fits.pr n).2 hn) K).trans (tread_congr (fun _ hk => lens_congr hl hk) fun k hk => by rw [C.fits.nm, C'.fits.nm, hN k hk])).trans
    (C'.told.tgt m ((C'.fits.pr m).2 hm) K).symm
end Read

theorem sub_full {B : Set Pl} {y : ℕ → Pl} (h : ∀ i, y i ∈ B) : sub pole B (code y) = code y := by
  funext k
  refine (sub_spec pole (show (code y k).1 = true from rfl)).2 ⟨k,rfl,⟨rfl,h k⟩,?_⟩
  have : ∀ i, code y i ∈ tg B := fun i => ⟨rfl,h i⟩
  simp [this]

theorem code_inj {y y' : ℕ → Pl} (h : code y = code y') : y = y' := funext fun i => congrArg Prod.snd (congrFun h i)

theorem target_list {B V : Window} (h : onSphere V ⊆ onSphere B) {σ τ : P598.Slice} {n m : ℕ}
    (e : sub pole (onSphere B) (code fun i => targetPoint (P598.alone σ) 0 n i) = sub pole (onSphere B) (code fun i => targetPoint (P598.alone τ) 0 m i)) (k : ℕ) :
    P598.localTarget σ n V k = P598.localTarget τ m V k := by
  have e1 := congrArg (sub pole (onSphere V)) e
  rw [sub_sub pole h, sub_sub pole h] at e1
  have e2 := congrFun e1 k
  rw [sub_code, sub_code] at e2
  exact P1990.enc_injective pole e2

/-! ### Patterns -/

theorem dom_eq {C C' : UnroutedCaller} {L : Window} (hp : restrictCaller C L [] = restrictCaller C' L []) :
    points C.node.domain ∩ points L = points C'.node.domain ∩ points L := by
  have e2 : interior (points C.node.domain ∩ points L) = interior (points C'.node.domain ∩ points L) := congrArg (fun p : CellPattern => points p.domain) hp
  have o : ∀ N : Window, interior (points N ∩ points L) = points N ∩ points L := fun N => (N.isOpen.inter L.isOpen).interior_eq
  rwa [o, o] at e2

theorem front_eq {C C' : UnroutedCaller} {L : Window} (hp : restrictCaller C L [] = restrictCaller C' L []) :
    frontier (points C.node.domain) ∩ points L ⊆ frontier (points C'.node.domain) := by
  have e : closure (frontier (points C.node.domain) ∩ points L) = closure (frontier (points C'.node.domain) ∩ points L) :=
    congrArg (fun p : CellPattern => (p.rim.1 : Set ℂ)) hp
  refine subset_closure.trans (e.subset.trans ?_)
  exact closure_minimal inter_subset_left isClosed_frontier

theorem meet_eq {S S' : Set ℂ} {L V : Window} (e : closure (S ∩ points L) = closure (S' ∩ points L)) (hV : points V ⊆ points L) (h : (S ∩ points V).Nonempty) : (S' ∩ points V).Nonempty := by
  obtain ⟨x,h1,h2⟩ := h
  have h3 : x ∈ closure (S' ∩ points L) := e ▸ subset_closure ⟨h1,hV h2⟩
  obtain ⟨y,h4,h5⟩ := mem_closure_iff.1 h3 (points V) V.isOpen h2
  exact ⟨y,h5.1,h4⟩

/-- Rim or layers meet V. -/
theorem touch_eq {C C' : UnroutedCaller} {L V : Window} (hp : restrictCaller C L [] = restrictCaller C' L []) (hV : points V ⊆ points L)
    (h : ((frontier (points C.node.domain) ∪ stageTrace C 0 ∪ stageTrace C 1) ∩ points V).Nonempty) :
    ((frontier (points C'.node.domain) ∪ stageTrace C' 0 ∪ stageTrace C' 1) ∩ points V).Nonempty := by
  have e0 : closure (frontier (points C.node.domain) ∩ points L) = closure (frontier (points C'.node.domain) ∩ points L) :=
    congrArg (fun p : CellPattern => (p.rim.1 : Set ℂ)) hp
  have e1 : ∀ i, closure (stageTrace C i ∩ points L) = closure (stageTrace C' i ∩ points L) := fun i =>
    congrArg (fun p : CellPattern => ((p.layers i).1 : Set ℂ)) hp
  obtain ⟨x,(h1 | h1) | h1,h2⟩ := h
  · exact (meet_eq e0 hV ⟨x,h1,h2⟩).mono (inter_subset_inter_left _ fun y hy => .inl (.inl hy))
  · exact (meet_eq (e1 0) hV ⟨x,h1,h2⟩).mono (inter_subset_inter_left _ fun y hy => .inl (.inr hy))
  · exact (meet_eq (e1 1) hV ⟨x,h1,h2⟩).mono (inter_subset_inter_left _ fun y hy => .inr hy)

theorem dom_meet {C C' : UnroutedCaller} {L V : Window} (hp : restrictCaller C L [] = restrictCaller C' L []) (hV : points V ⊆ points L)
    (h : (points C.node.domain ∩ points V).Nonempty) : (points C'.node.domain ∩ points V).Nonempty := by
  obtain ⟨x,h1,h2⟩ := h
  exact ⟨x,((dom_eq hp).subset ⟨h1,hV h2⟩).1,h2⟩

/-- Partners cross together. -/
theorem cross_of {b b' : Base} {n m : ℕ} {L V O : Window} (hp : Partner L b b' n m) (hV : points V ⊆ points L) (hO : points O ⊆ points L)
    (h : CrossingCaller (callerOf b n) (points V) (points O)) : CrossingCaller (callerOf b' m) (points V) (points O) := by
  refine ⟨touch_eq hp.1 hV h.1,dom_meet hp.1 hV h.2.1,fun hc => h.2.2 ?_⟩
  have hs := hp.2.2 (.inr (hc.trans hO))
  rw [hs.1]; exact hc

/-- A frontier point in L gives a rim and a domain in L. -/
theorem touches_at {b : Base} {n : ℕ} {L : Window} {v : ℂ} (hv : v ∈ frontier (points (callerOf b n).node.domain)) (hL : v ∈ points L) : Touches b n L := by
  refine ⟨⟨v,.inl (.inl hv),hL⟩,?_⟩
  obtain ⟨y,h1,h2⟩ := mem_closure_iff.1 (frontier_subset_closure hv) (points L) L.isOpen hL
  exact ⟨y,h2,h1⟩

/-! ### Marks -/

/-- Patterns of the crossing callers with source in V. -/
def srcMark (L V O : Window) (w : P1868.Full) : Set CellPattern :=
  {p | ∃ n, isPresent w.2.1.1 n ∧ CrossingCaller (callerOf w.2.1.1 n) (points V) (points O) ∧ sourcePoint (P598.alone w.2.1) 0 n ∈ onSphere V ∧ p = restrictCaller (callerOf w.2.1.1 n) L []}

/-- The pattern of the blue root caller, if the root point is in V or the central loop in O. -/
def rootMark (R : Reader) (L V O : Window) (w : P1868.Full) : Option CellPattern :=
  if w.2.2 ∈ onSphere V ∨ rootTrace w.2.1.1 ⊆ onSphere O then some (restrictCaller (callerOf w.2.1.1 (R.rt w.2.1.1)) L []) else none

/-- The blue root caller is a root, and the root point is on the central loop. -/
theorem Copy.isRoot {R : Reader} {N : Spot → ℕ → Base → ℕ → ℕ} {a : Spot} {σ : J₀ → ℝ} {w : P1868.Full} (C : Copy R N a σ w) :
    K13.IsRoot (K13.withBase w.2.1.1) true (R.rt w.2.1.1) := by
  obtain ⟨T,hT,-⟩ := C.nice.shown.tour
  rw [C.fits.rt]; exact hT.roots true

theorem Copy.root_mem {R : Reader} {N : Spot → ℕ → Base → ℕ → ℕ} {a : Spot} {σ : J₀ → ℝ} {w : P1868.Full} (C : Copy R N a σ w) :
    ∃ v ∈ frontier (points (callerOf w.2.1.1 (R.rt w.2.1.1)).node.domain), w.2.2 = pt v := by
  have hr := root_rim C.nice.typ C.isRoot
  have hm := C.isRoot
  obtain ⟨T,hT,-⟩ := C.nice.shown.tour
  have h1 := hT.blue.touch
  have h2 : ‖(T []).touch‖ = 1 := hT.blue.circle
  obtain ⟨v,hv,e⟩ := rim_in C.nice.typ (n := R.rt w.2.1.1) hm.1 hr.1 h2
  rw [C.fits.rt] at e
  exact ⟨v,hv,h1.symm.trans e⟩

section Pair
variable {R : Reader} {N : Spot → ℕ → Base → ℕ → ℕ} {a : Spot} {σ : J₀ → ℝ} {w w' : P1868.Full} (C : Copy R N a σ w) (C' : Copy R N a σ w')
variable {K : ℕ} {V O : Window} (hVO : points V ⊆ points O) (hOL : points O ⊆ points (level a K)) (hOb : Bornology.IsBounded (points O))
variable (hF : restrictField (level a K) (K13.frameOf w).1.1.1 = restrictField (level a K) (K13.frameOf w').1.1.1)
variable (hA : AgreeIn (level a K) (fun b b' n m => ∀ k ≤ K, N a k b n = N a k b' m) w.2.1.1 w'.2.1.1)
include C C' hOL hA

/-- Callers inside O have the same ends. -/
theorem inside_same (hOb : Bornology.IsBounded (points O)) {n m : ℕ} (hn : isPresent w.2.1.1 n) (hm : isPresent w'.2.1.1 m) (hi : InternalCaller (callerOf w.2.1.1 n) (points O))
    (hs : SameCaller (callerOf w.2.1.1 n) (callerOf w'.2.1.1 m)) :
    sourcePoint (P598.alone w.2.1) 0 n = sourcePoint (P598.alone w'.2.1) 0 m ∧ ∀ i, targetPoint (P598.alone w.2.1) 0 n i = targetPoint (P598.alone w'.2.1) 0 m i := by
  have T := C.nice.typ
  have T' := C'.nice.typ
  by_cases h1 : (callerOf w.2.1.1 n).kind = 1
  · have a1 := (P1896.half_iff _ _).1 h1
    have a2 := (P1896.half_iff _ _).1 (hs.2.2.1 ▸ h1)
    exact ⟨(P1868.source_half (D := w.2) T.tidy a1).trans (P1868.source_half (D := w'.2) T'.tidy a2).symm,
      fun i => (P1868.target_half (D := w.2) T.tidy a1 i).trans (P1868.target_half (D := w'.2) T'.tidy a2 i).symm⟩
  · have hn1 : K13.Met w.2.1 n := ⟨hn,h1⟩
    have hm1 : K13.Met w'.2.1 m := ⟨hm,fun e => h1 (hs.2.2.1.trans e)⟩
    have hi' : InternalCaller (callerOf w'.2.1.1 m) (points O) := by unfold InternalCaller at hi ⊢; rw [← hs.1]; exact hi
    have reg : ∀ {D : Window}, closure (points D) ⊆ points O → P227.Reg D := fun h => by
      obtain ⟨r,hr⟩ := hOb.subset_closedBall 0
      obtain ⟨M,hM⟩ := exists_nat_ge r
      exact ⟨M,.inl ((subset_closure.trans h).trans (hr.trans (Metric.closedBall_subset_closedBall hM)))⟩
    have inL : ∀ {u : P1759.Frame} (_ : Typ u) {n : ℕ} (_ : K13.Met (P1759.idle u.2) n) (_ : InternalCaller (callerOf u.2 n) (points O)) {z : ℂ} (_ : ‖z‖ = 1),
        (K13.quantum (K13.withBase u.2) n).embed z ∈ lev a K := fun {u} T {n} hn hi {z} hz => by
      obtain ⟨v,hv,e⟩ := rim_in T hn (reg hi) hz
      rw [e]; exact ⟨v,hOL (hi (frontier_subset_closure hv)),rfl⟩
    have G := C.nice.ends n hn1
    have G' := C'.nice.ends m hm1
    obtain ⟨v,hv,-⟩ := rim_in T (n := n) hn1 (reg hi) G.1
    obtain ⟨m',hm',hP,hN⟩ := hA.2.2 n hn (touches_at hv (hOL (hi (frontier_subset_closure hv))))
    have hS := hP.2.2 (.inl (hi.trans hOL))
    obtain rfl : m' = m := T'.unique hm' hm (hS.1.symm.trans hs.1) (hS.2.2.1.symm.trans hs.2.2.1)
    refine ⟨read_source C C' hn hm hP.2.1 hN (inL T hn1 hi G.1) (inL T' hm1 hi' G'.1),?_⟩
    have h2 := read_list C C' hn hm hP.2.1 hN
    have j1 : ∀ i, targetPoint (P598.alone w.2.1) 0 n i ∈ lev a K := fun i => inL T hn1 hi (G.2.2 i).1
    have j2 : ∀ i, targetPoint (P598.alone w'.2.1) 0 m' i ∈ lev a K := fun i => inL T' hm1 hi' (G'.2.2 i).1
    rw [sub_full j1, sub_full j2] at h2
    exact fun i => congrFun (code_inj h2) i

include hVO
/-- Crossing callers have partners with the same ends in V. -/
theorem crossing_same (hS : srcMark (level a K) V O w = srcMark (level a K) V O w') {n : ℕ} (hn : isPresent w.2.1.1 n) (hc : CrossingCaller (callerOf w.2.1.1 n) (points V) (points O)) :
    ∃ m, isPresent w'.2.1.1 m ∧ CrossingCaller (callerOf w'.2.1.1 m) (points V) (points O) ∧ restrictCaller (callerOf w.2.1.1 n) V [] = restrictCaller (callerOf w'.2.1.1 m) V [] ∧
      (sourcePoint (P598.alone w.2.1) 0 n ∈ onSphere V ∨ sourcePoint (P598.alone w'.2.1) 0 m ∈ onSphere V →
        sourcePoint (P598.alone w.2.1) 0 n = sourcePoint (P598.alone w'.2.1) 0 m) ∧
      ∀ k, P598.localTarget w.2.1 n V k = P598.localTarget w'.2.1 m V k := by
  have hVL := hVO.trans hOL
  have hVL' : onSphere V ⊆ lev a K := image_mono hVL
  obtain ⟨m,hm,hP,hN⟩ := hA.2.2 n hn ⟨hc.1.mono (inter_subset_inter_right _ hVL),hc.2.1.mono (inter_subset_inter_right _ hVL)⟩
  have hc' := cross_of hP hVL hOL hc
  have key : ∀ {u u' : P1868.Full} (_ : Copy R N a σ u) {k l : ℕ} (_ : isPresent u.2.1.1 k) (_ : isPresent u.2.1.1 l) (_ : rimLength u.2.1.1 k (level a K) ≠ 0)
      (_ : restrictCaller (callerOf u.2.1.1 k) (level a K) [] = restrictCaller (callerOf u.2.1.1 l) (level a K) []), k = l := fun D k l hk hl hr hp =>
    P1898.germ_unique D.nice.typ hk hl (dom_eq hp) (congrArg CellPattern.kind hp) (P1898.rim_meets D.nice.typ hk hr)
  have ne : ∀ {u : P1868.Full} (_ : Copy R N a σ u) {k : ℕ} (_ : isPresent u.2.1.1 k) (_ : sourcePoint (P598.alone u.2.1) 0 k ∈ onSphere V), rimLength u.2.1.1 k (level a K) ≠ 0 :=
    fun D k hk hx h0 => (D.told.src k ((D.fits.pr k).2 hk) K (hVL' hx)).1 (by
      have := congrArg (fun μ : Measure Pl => μ univ) h0
      rw [rim_len] at this
      exact (Measure.restrict_apply_univ _).symm.trans this)
  refine ⟨m,hm,hc',P227.restrict_smaller hVL hP.1,fun h => ?_,target_list hVL' (read_list C C' hn hm hP.2.1 hN)⟩
  have both : sourcePoint (P598.alone w.2.1) 0 n ∈ onSphere V ∧ sourcePoint (P598.alone w'.2.1) 0 m ∈ onSphere V := by
    rcases h with h | h
    · refine ⟨h,?_⟩
      have h1 : restrictCaller (callerOf w.2.1.1 n) (level a K) [] ∈ srcMark (level a K) V O w' := hS ▸ ⟨n,hn,hc,h,rfl⟩
      obtain ⟨m',q1,q2,q3,q4⟩ := h1
      obtain rfl : m' = m := key (u' := w') C' q1 hm (ne C' q1 q3) (q4.symm.trans hP.1)
      exact q3
    · refine ⟨?_,h⟩
      have h1 : restrictCaller (callerOf w'.2.1.1 m) (level a K) [] ∈ srcMark (level a K) V O w := hS ▸ ⟨m,hm,hc',h,rfl⟩
      obtain ⟨n',q1,q2,q3,q4⟩ := h1
      obtain rfl : n' = n := key (u' := w) C q1 hn (ne C q1 q3) (q4.symm.trans hP.1.symm)
      exact q3
  exact read_source C C' hn hm hP.2.1 hN (hVL' both.1) (hVL' both.2)

include hF
/-- The root points are the same. -/
theorem root_same (hR : rootMark R (level a K) V O w = rootMark R (level a K) V O w') (hb : w.2.2 ∈ onSphere V ↔ w'.2.2 ∈ onSphere V)
    (h : rootTrace w.2.1.1 ⊆ onSphere O ∨ w.2.2 ∈ onSphere V ∨ w'.2.2 ∈ onSphere V) : w.2.2 = w'.2.2 := by
  have hOL' : onSphere O ⊆ lev a K := image_mono hOL
  have hVL' : onSphere V ⊆ lev a K := image_mono (hVO.trans hOL)
  have tr : ∀ {u : P1868.Full} (_ : Copy R N a σ u), rootTrace u.2.1.1 ⊆ onSphere O → u.2.2 ∈ lev a K := fun {u} D h => by
    obtain ⟨v,hv,e⟩ := D.root_mem
    refine hOL' (h ?_)
    have e0 : pt '' frontier (points (callerOf u.2.1.1 (R.rt u.2.1.1)).node.domain) = rootTrace u.2.1.1 := (root_rim D.nice.typ D.isRoot).2.1
    rw [e, ← e0]
    exact ⟨v,hv,rfl⟩
  have go : ∀ (_ : w.2.2 ∈ onSphere V ∨ rootTrace w.2.1.1 ⊆ onSphere O) (_ : w'.2.2 ∈ onSphere V ∨ rootTrace w'.2.1.1 ⊆ onSphere O), w.2.2 = w'.2.2 := fun h1 h2 => by
    unfold rootMark at hR
    rw [ite_eq_left h1, ite_eq_left h2] at hR
    have hl := P1896.rim_eq C.nice.typ C'.nice.typ hF (n := R.rt w.2.1.1) (m := R.rt w'.2.1.1) C.fits.root C'.fits.root (Option.some.inj hR)
    exact read_root C C' hl (h1.elim (fun h => hVL' h) (tr C)) (h2.elim (fun h => hVL' h) (tr C'))
  rcases h with h | h | h
  · exact go (.inr h) (.inr (hA.2.1 (h.trans hOL') ▸ h))
  · exact go (.inl h) (.inl (hb.1 h))
  · exact go (.inl (hb.2 h)) (.inl h)

include hOb
/-- **Two copies with the same seeds and marks have the same data in V, seen from O.** -/
theorem pair_same (hS : srcMark (level a K) V O w = srcMark (level a K) V O w') (hR : rootMark R (level a K) V O w = rootMark R (level a K) V O w')
    (hb : w.2.2 ∈ onSphere V ↔ w'.2.2 ∈ onSphere V) : K13.SameLocal V O w.2 w'.2 := by
  refine ⟨⟨P223.localField_le hOL hA.1,fun h => hA.2.1 (h.trans (image_mono hOL)),fun n m hn hm hi hs => ?_,fun n hn hc => ?_⟩,fun h => ?_⟩
  · exact inside_same C C' hOL hA hOb hn hm hi hs
  · exact crossing_same C C' hVO hOL hA hS hn hc
  · exact root_same C C' hVO hOL hF hA hR hb h

end Pair

end CriticalFK.P1815
#print axioms CriticalFK.P1815.pair_same
