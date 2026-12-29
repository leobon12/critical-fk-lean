import CriticalFK.P227Internal
import CriticalFK.P227Intervals

/-! P227: **P6.14, the finite list.** -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open IGBlueprint hiding Wall
open scoped Classical
namespace CriticalFK.P227
open S10 S11 P223

variable {K : Set ℂ} {U : Window} {d : DepthReader} {w : ComparisonSample} {Z : Wins K U} {m : ℕ} {A : Balls (closure (points Z.V')) U Z.δ m} {O : Fin m → Window}
  {L : List DirectedPortion} {s s' n n' : ℕ}

theorem Wins.leU (Z : Wins K U) : points Z.V₁ ⊆ points U := Z.s1.trans (Z.s2.trans (Z.s3.trans Z.s4))

/-! ### Internal callers -/

def pres (d : DepthReader) (w : ComparisonSample) (Z : Wins K U) (s : ℕ) : Set Key := {k | ∃ n, internalRelevant d w s n K Z.V₁ ∧ key (slotCaller d w.1 s n) = k}
def bigs (d : DepthReader) (w : ComparisonSample) {m : ℕ} (A : Balls (closure (points Z.V')) U Z.δ m) (O : Fin m → Window) (s : ℕ) : Set (Pic m) :=
  {r | ∃ C, CanonicalCaller d (w.1.scalar s) (w.1.roots s) C ∧ A.Big C ∧ r = A.pic O C}

theorem relevant_same (h : internalRelevant d w s n K Z.V₁) (hp : Present d w.1 s' n') (hs : SameCaller (slotCaller d w.1 s n) (slotCaller d w.1 s' n')) :
    internalRelevant d w s' n' K Z.V₁ := by
  refine ⟨hp, ?_, ?_⟩
  · unfold InternalCaller; rw [← hs.1]; exact h.2.1
  · rw [← hs.1]; exact h.2.2

theorem node_dom (J : AuxiliaryField) (r n : ℕ) (t : Side) (a e : List ℕ) :
    points (callerFrom d J r n t (a ++ e)).node.domain ⊆ points (callerFrom d J r n t a).node.domain := by
  induction e using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton e i ih =>
    have h : (callerFrom d J r n t (a ++ (e ++ [i]))).node = nextHalf (callerFrom d J r n t a).root.mean (callerFrom d J r n t (a ++ e)).node i := by
      rw [← List.append_assoc]; exact P214.sweepNode_append_singleton _ _ _ (a ++ e) i
    rw [h]
    exact fun z hz => ih (P202.cell_le' _ _ _ hz)

theorem pres_sub (H : World d w Z A O) (R : Roots d w.1 U) (h : bigs d w A O s = bigs d w A O s') : pres d w Z s ⊆ pres d w Z s' := by
  rintro k ⟨n, hn, rfl⟩
  obtain ⟨n₀, t, a, W, hC, e⟩ := P231.slot_at hn.1
  suffices ∃ k', Present d w.1 s' k' ∧ SameCaller (slotCaller d w.1 s n) (slotCaller d w.1 s' k') by
    obtain ⟨k', h1, h2⟩ := this
    exact ⟨k', relevant_same hn h1 h2, (key_iff_same.2 h2).symm⟩
  by_cases h0 : closure (points (callerFrom d (w.1.scalar s) (w.1.roots s) n₀ t []).node.domain) ⊆ points Z.V₁
  · refine R.base s s' n hn.1 ?_
    have er : (slotCaller d w.1 s n).root.domain = (callerFrom d (w.1.scalar s) (w.1.roots s) n₀ t []).node.domain := by rw [e]; rfl
    rw [er, closure_on (Z.k1.of_isClosed_subset isClosed_closure (h0.trans subset_closure))]
    exact image_mono (h0.trans Z.leU)
  have hin : closure (points (callerFrom d (w.1.scalar s) (w.1.roots s) n₀ t a).node.domain) ⊆ points Z.V₁ := e ▸ hn.2.1
  obtain ⟨a₁, i, f, rfl, h1, h2⟩ := split_at (R := fun a => closure (points (callerFrom d (w.1.scalar s) (w.1.roots s) n₀ t a).node.domain) ⊆ points Z.V₁) a h0 hin
  obtain ⟨c1, -⟩ := ancestor (d := d) hC.wall hC.parity hC.root hC.present
  have hbig : A.Big (callerFrom d (w.1.scalar s) (w.1.roots s) n₀ t a₁) := by
    intro j hj
    obtain ⟨x, hx, hxK⟩ := hn.2.2
    rw [e] at hx
    have hx' := hj (subset_closure (node_dom _ _ _ _ _ _ hx))
    exact h1 fun y hy => Z.s0 (Z.nearK x hxK y (A.small j x hx' y (hj hy)))
  obtain ⟨C', hC', hbig', hpic⟩ : A.pic O (callerFrom d (w.1.scalar s) (w.1.roots s) n₀ t a₁) ∈ bigs d w A O s' := h ▸ ⟨_, c1, hbig, rfl⟩
  obtain ⟨n', t', a', W', k1, k2, k3, rfl, k5⟩ := hC'
  have hVK : points Z.V₁ ⊆ closure (points Z.V') := Z.s1.trans (Z.s2.trans (Z.s3.trans subset_closure))
  obtain ⟨g1, g2⟩ := transfer H.base hC ⟨k1, k2, k3, k5⟩ hbig hbig' hpic hVK Z.leU (Z.k1.isBounded.subset subset_closure) h2
  obtain ⟨k, g3, g4⟩ := P231.exists_slot g1
  exact ⟨k, g3, e ▸ P231.sameCaller_trans g2 g4⟩

theorem bigs_finite (H : World d w Z A O) : (range (bigs d w A O)).Finite :=
  H.base.finite.finite_subsets.subset (by rintro _ ⟨s, rfl⟩ r ⟨C, h1, -, h3⟩; exact ⟨s, C, h1, h3⟩)

/-- The reading of an internal caller, one for each key. -/
def inner (d : DepthReader) (w : ComparisonSample) (Z : Wins K U) (L : List DirectedPortion) (D : Window) (c : ℝ) (sd : Bool) (k : Fin 3) : TargetSystem Sph :=
  if h : ∃ x : ℕ × ℕ, internalRelevant d w x.1 x.2 K Z.V₁ ∧ key (slotCaller d w.1 x.1 x.2) = (D, c, sd, k) then rd d w Z L h.choose else rd d w Z L (0, 0)

theorem inner_same (H : World d w Z A O) (h : internalRelevant d w s n K Z.V₁) :
    SameTargetSystem (localBoundaryMeasure w s n Z.V) (targetPoint w s n) (targetReadout d w s n (pt '' K) Z.V Z.V₁ L)
      (inner d w Z L (slotCaller d w.1 s n).node.domain (slotCaller d w.1 s n).node.mean (slotCaller d w.1 s n).interiorSide (slotCaller d w.1 s n).kind) := by
  have hx : ∃ x : ℕ × ℕ, internalRelevant d w x.1 x.2 K Z.V₁ ∧ key (slotCaller d w.1 x.1 x.2) =
      ((slotCaller d w.1 s n).node.domain, (slotCaller d w.1 s n).node.mean, (slotCaller d w.1 s n).interiorSide, (slotCaller d w.1 s n).kind) := ⟨(s, n), h, rfl⟩
  unfold inner
  rw [dite_eq_left hx]
  obtain ⟨h1, h2⟩ := hx.choose_spec
  have hs := P231.sameCaller_symm (key_iff_same.1 h2)
  have T := twin_of H h.1 h1.1 (h.2.1.trans Z.leU) hs
  exact T.system H.sampU (Z.k1.of_isClosed_subset isClosed_closure (h.2.1.trans subset_closure)) (Z.s0.trans Z.leU)

/-! ### Crossing callers -/

theorem restrict_origins {C C' : UnroutedCaller} {V V₁ : Window} {o o' : DepthOrigins} (h1 : V₁ ≤ V) (h : restrictCaller C V o = restrictCaller C' V o') :
    restrictCaller C V₁ o = restrictCaller C' V₁ o' := by
  have e := restrict_smaller h1 h
  have a1 : (restrictCaller C V₁ []).domain = (restrictCaller C' V₁ []).domain := congrArg CellPattern.domain e
  have a2 : (restrictCaller C V₁ []).rim = (restrictCaller C' V₁ []).rim := congrArg CellPattern.rim e
  have a3 : (restrictCaller C V₁ []).layers = (restrictCaller C' V₁ []).layers := congrArg CellPattern.layers e
  have a4 : (restrictCaller C V₁ []).grouping = (restrictCaller C' V₁ []).grouping := congrArg CellPattern.grouping e
  have a5 : (restrictCaller C V₁ []).side = (restrictCaller C' V₁ []).side := congrArg CellPattern.side e
  have a6 : (restrictCaller C V₁ []).kind = (restrictCaller C' V₁ []).kind := congrArg CellPattern.kind e
  have a7 : (restrictCaller C V o).relativeDepth = (restrictCaller C' V o').relativeDepth := congrArg CellPattern.relativeDepth h
  exact pattern_ext a1 a2 a3 a4 a5 a6 a7

def cros (d : DepthReader) (w : ComparisonSample) (Z : Wins K U) {m : ℕ} (A : Balls (closure (points Z.V')) U Z.δ m) (O : Fin m → Window) (L : List DirectedPortion)
    (o : ℕ → DepthOrigins) (s : ℕ) : Set (CellPattern × TargetSystem Sph) :=
  {e | ∃ n, crossingRelevant d w s n K Z.V₁ ∧ e = (restrictCaller (slotCaller d w.1 s n) Z.V (o s), sysOf d w Z A O L (cls d w Z A O L (s, n)))}

theorem cros_finite (H : World d w Z A O) (N : Marks d w Z A L) {o : ℕ → DepthOrigins} {V : Window} (hV : closure (points Z.V) ⊆ points V) {ps : List CellPattern}
    (hps : ∀ s C, CanonicalCaller d (w.1.scalar s) (w.1.roots s) C → CrossingCaller C (points V) (points Z.V₁) → restrictCaller C V (o s) ∈ ps) :
    (⋃ s, cros d w Z A O L o s).Finite := by
  let I : Set (ℕ × ℕ) := {x | crossingRelevant d w x.1 x.2 K Z.V₁}
  have hKV : K ⊆ points V := Z.k0.trans (subset_closure.trans hV)
  have h1 : ((fun x : ℕ × ℕ => restrictCaller (slotCaller d w.1 x.1 x.2) Z.V (o x.1)) '' I).Finite :=
    finite_of_key (k := fun x : ℕ × ℕ => restrictCaller (slotCaller d w.1 x.1 x.2) V (o x.1))
      (ps.finite_toSet.subset (by
        rintro _ ⟨x, hx, rfl⟩
        exact hps _ _ hx.1.1 ⟨hx.2.1.mono (inter_subset_inter_right _ hKV), hx.2.2.1.mono (inter_subset_inter_right _ hKV), hx.2.2.2⟩))
      fun i _ j _ hij => restrict_origins (fun z hz => hV (subset_closure hz)) hij
  refine (h1.prod ((cls_finite H N).image (sysOf d w Z A O L))).subset ?_
  rintro _ ⟨_, ⟨s, rfl⟩, n, hn, rfl⟩
  exact ⟨⟨(s, n), hn, rfl⟩, _, ⟨(s, n), ⟨hn.1, crossing_big hn⟩, rfl⟩, rfl⟩

/-! ### The alternatives -/

def listOf {α : Type*} (X : Set α) : List α := if h : X.Finite then h.toFinset.toList else []
theorem mem_listOf {α : Type*} {X : Set α} (h : X.Finite) (x : α) : x ∈ listOf X ↔ x ∈ X := by
  unfold listOf; rw [dite_eq_left h]; simp

def alt (d : DepthReader) (w : ComparisonSample) (Z : Wins K U) (L : List DirectedPortion) (x : Set (CellPattern × TargetSystem Sph) × Set Key) : TargetFamilyPattern where
  crossing := listOf x.1
  internal := inner d w Z L
  internalPresent D c sd k := decide ((D, c, sd, k) ∈ x.2)

theorem families (H : World d w Z A O) (N : Marks d w Z A L) (R : Roots d w.1 U) (hF : FiniteCallerPatterns d w.1.scalar w.1.roots (closure (points Z.V)) Z.V₁) :
    FiniteTargetFamilies d w K Z.V U := by
  obtain ⟨V, hV1, -, o, ⟨charts, hc1, hc2, hc3⟩, ps, hps⟩ := hF
  have hU := cros_finite H N hV1 hps
  have hX : ∀ s, (cros d w Z A O L o s).Finite := fun s => hU.subset (subset_iUnion _ s)
  let X : ℕ → Set (CellPattern × TargetSystem Sph) × Set Key := fun s => (cros d w Z A O L o s, pres d w Z s)
  have hfin : (X '' univ).Finite := by
    refine finite_of_key (k := fun s => (cros d w Z A O L o s, bigs d w A O s)) ?_ ?_
    · refine (hU.finite_subsets.prod (bigs_finite H)).subset ?_
      rintro _ ⟨s, -, rfl⟩
      exact ⟨show cros d w Z A O L o s ⊆ _ from subset_iUnion (cros d w Z A O L o) s, s, rfl⟩
    · intro s _ s' _ h
      have h2 : bigs d w A O s = bigs d w A O s' := congrArg Prod.snd h
      have h3 : cros d w Z A O L o s = cros d w Z A O L o s' := congrArg Prod.fst h
      exact Prod.ext h3 (Subset.antisymm (pres_sub H R h2) (pres_sub H R h2.symm))
  refine ⟨Z.V₁, margin, L, o, ⟨charts, fun B hB => (hc1 B hB).trans Z.leU, (Z.k0.trans subset_closure).trans hc2, hc3⟩, anchors_complete H N,
    ⟨hfin.toFinset.toList.map (alt d w Z L), fun s => ⟨alt d w Z L (X s), List.mem_map_of_mem (by simp), ?_⟩, ?_⟩, ?_⟩
  · refine ⟨fun n hn => ⟨_, (mem_listOf (hX s) _).2 ⟨n, hn, rfl⟩, sys_same H N hn.1 (crossing_big hn)⟩, fun e he => ?_, fun n hn => ?_, fun D c sd k h => ?_⟩
    · obtain ⟨n, hn, rfl⟩ := (mem_listOf (hX s) _).1 he
      exact ⟨n, hn, rfl, sys_same H N hn.1 (crossing_big hn)⟩
    · exact ⟨decide_eq_true ⟨n, hn, rfl⟩, inner_same H hn⟩
    · obtain ⟨n, hn, e⟩ := of_decide_eq_true h
      obtain ⟨e1, e⟩ := Prod.mk.inj e
      obtain ⟨e2, e⟩ := Prod.mk.inj e
      obtain ⟨e3, e4⟩ := Prod.mk.inj e
      exact ⟨n, hn, e1, e2, e3, e4⟩
  · intro R hR S hS
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hR
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hS
    rfl
  · intro s t n hn hr
    obtain ⟨k, h1, h2⟩ := R.base s t n hn.1 hr
    exact ⟨k, relevant_same hn h1 h2, h2⟩

theorem P6_14_finite_inp (I : Inp) (hl : S10.P6_1_local) : CriticalFK.S11.P6_14_finite := by
  intro d hd K U p q P hP
  have := hP.1
  obtain ⟨Z⟩ := exists_wins hP.2.1.1 hP.2.1.2.1
  obtain ⟨m, ⟨A⟩⟩ := exists_balls Z.comp Z.c4 Z.pos
  obtain ⟨Q, hQp, hQ, hc⟩ := exists_coupling I hP Z.le'
  refine ⟨Z.V, Z.k0, Z.c0.trans Z.leU, Q, hQp, hQ, ?_⟩
  have hB : Buffered (closure (points Z.V)) Z.V₁ p q := ⟨Z.kV, Z.c0, hP.2.1.2.2.1, fun h => hP.2.1.2.2.2.1 (image_mono Z.leU h), fun h => hP.2.1.2.2.2.2 (image_mono Z.leU h)⟩
  filter_upwards [world_ae I hd hP Z A hQ hc, ae_base hQ (roots_ae I.a I.b I.h hl hP), ae_base hQ (patterns_ae I.p11 I.a I.b I.h I.f hd hP Z.leU hB)] with w h1 h2 h3
  obtain ⟨O, H⟩ := h1
  obtain ⟨L, N⟩ := H.marks
  exact ⟨locally_coupled H, families H N h2 h3⟩

end CriticalFK.P227
#print axioms CriticalFK.P227.P6_14_finite_inp
