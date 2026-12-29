import CriticalFK.P2006Plan
import CriticalFK.P1896

/-! P2075: **`P2006.Gap4`** (frames). V inside a connected window O inside U: few callers cross V and leave O, and the copies of the exploration fall into finitely many classes in which every caller
inside V is a caller of the other copy. The proof is that of P1896 with O in place of U: the common field J' and the central loop on O come from `K13.Knows`, no lengths are read, so the
exploration need not be tidy. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open IGBlueprint hiding Wall Frame
open scoped ENNReal Classical
namespace CriticalFK.P2075
open S10 S11 P227 P1896 I01
open K13 (IsExploration)

theorem depth_spec : S11.IsGraphDepth K13.depth := fun _ _ _ => rfl

/-! ### One exploration -/

def fieldOf (D : K13.Data) : AuxiliaryField := D.1.1.1
def rootOf (D : K13.Data) : ℕ := D.1.1.2.2.1
/-- The trace of the central wall. -/
def ring (D : K13.Data) : Set Sph := wallTrace (comparisonWalls (fieldOf D)) (rootOf D)

/-- What holds for almost every exploration. -/
structure Typ (D : K13.Data) : Prop where
  good : Good (fieldOf D)
  fair : P231.Fair (fieldOf D)
  rooted : Rooted (fieldOf D) (rootOf D)

/-- Few callers cross V and leave O. -/
theorem Typ.few {D : K13.Data} (h : Typ D) {V O : Window} (hV : P598.Inside V O) : P2006.Few V O D := by
  obtain ⟨δ, hδ, hs⟩ := hV.1.exists_thickening_subset_open O.isOpen hV.2
  refine (large_finite (d := K13.depth) (b := (K13.alone D.1).1) (s := 0) depth_spec h.good h.fair h.rooted
    (hV.1.isBounded.subset subset_closure) (ENNReal.ofReal_pos.2 hδ)).subset ?_
  rintro n ⟨h1, -, ⟨x, hx, hxV⟩, h3⟩
  refine ⟨h1.1, ⟨x, hx, hxV⟩, ?_⟩
  by_contra hd
  refine h3 fun y hy => hs (mem_thickening_iff.2 ⟨x, subset_closure hxV, ?_⟩)
  have h4 : edist y x < ENNReal.ofReal δ := by
    refine (Metric.edist_le_ediam_of_mem hy (subset_closure hx)).trans_lt ?_
    rw [Metric.ediam_closure]; exact not_le.1 hd
  rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff hδ] at h4

/-! ### Two explorations -/

/-- `P1896.partner` for a caller inside W, with the conclusion `Twin`. -/
theorem partner_in {K₂ : Set ℂ} {U : Window} {δ : ℝ} {m : ℕ} {A : Balls K₂ U δ m} {O : Fin m → Window} {d : DepthReader} {b : ComparisonBase} {s s' : ℕ} {V W : Window}
    (H : Base d b U A O) (hp : P231.CopyPair U (b.scalar s) (b.scalar s')) (hr : Rooted (b.scalar s') (b.roots s'))
    (hm : RootsMeet U (b.scalar s) (b.scalar s') (b.roots s) (b.roots s')) (h2 : pics d b A O s ⊆ pics d b A O s')
    (hWK : points W ⊆ K₂) (hWc : IsCompact (closure (points W))) (hWU : W ≤ U)
    (hδ : ∀ x ∈ points V, ∀ y, dist x y < δ → y ∈ points W) {n : ℕ} (hn : Present d b s n) (hin : closure (points (slotCaller d b s n).node.domain) ⊆ points W)
    (ht' : (points (slotCaller d b s n).node.domain ∩ points V).Nonempty) : ∃ k, Present d b s' k ∧ Twin (slotCaller d b s n) (slotCaller d b s' k) := by
  suffices ∃ C, CanonicalCaller d (b.scalar s') (b.roots s') C ∧ Twin (slotCaller d b s n) C by
    obtain ⟨C, c1, c2⟩ := this
    obtain ⟨k, k1, rfl⟩ := slot_of hp.fair' hr c1
    exact ⟨k, k1, c2⟩
  obtain ⟨n₀, t, a, X, hC, e⟩ := P231.slot_at hn
  rw [e] at hin ht' ⊢
  have hcpt : ∀ {S : Set ℂ}, closure S ⊆ points W → IsCompact (closure S) := fun h => hWc.of_isClosed_subset isClosed_closure (h.trans subset_closure)
  by_cases h0 : closure (points (callerFrom d (b.scalar s) (b.roots s) n₀ t []).node.domain) ⊆ points W
  · have e0 : (callerFrom d (b.scalar s) (b.roots s) n₀ t []).node.domain = sideWindow X t := by rw [P223.node_eq hC.wall]; rfl
    rw [e0] at h0
    obtain ⟨n', Y, c1, c2⟩ := copy_side hp hr hm hC (hcpt h0) (h0.trans hWU)
    exact ⟨_, ⟨n', t, a, Y, c1.wall, c1.parity, c1.root, rfl, c1.present⟩, c2⟩
  · obtain ⟨a₁, i, f, rfl, h3, h4⟩ := split_at (R := fun a => closure (points (callerFrom d (b.scalar s) (b.roots s) n₀ t a).node.domain) ⊆ points W) a h0 hin
    obtain ⟨c1, -⟩ := ancestor (d := d) hC.wall hC.parity hC.root hC.present
    have hbig : A.Big (callerFrom d (b.scalar s) (b.roots s) n₀ t a₁) := by
      intro j hj
      obtain ⟨x, hx, hxV⟩ := ht'
      have hx' := hj (subset_closure (node_dom _ _ _ _ _ _ hx))
      exact h3 fun y hy => hδ x hxV y (A.small j x hx' y (hj hy))
    obtain ⟨C', hC', hbig', hpic⟩ := h2 ⟨_, c1, hbig, rfl⟩
    obtain ⟨n', t', a', W', k1, k2, k3, rfl, k5⟩ := hC'
    obtain ⟨g1, g2⟩ := transfer_node H hC ⟨k1, k2, k3, k5⟩ hbig hbig' hpic hWK hWU (hWc.isBounded.subset subset_closure) h4
    exact ⟨_, ⟨n', t', _, W', g1.wall, g1.parity, g1.root, rfl, g1.present⟩, g2⟩

def pairBase (D E : K13.Data) : ComparisonBase := (P2006.two D E).1

variable {O V : Window} {Z : Geo O V} {L : P1896.Data Z K13.depth}

/-- The pictures of the big callers of one exploration. -/
def picsOf (L : P1896.Data Z K13.depth) (k : ℕ) (D : K13.Data) : Set (Pic Z.m) := pics K13.depth (K13.alone D.1).1 Z.A (L.O k (fieldOf D)) 0

/-- Two copies with the same finite data. -/
theorem twins {D E : K13.Data} (h : Typ D) (h' : Typ E) (f : Fit Z K13.depth (fieldOf D)) (f' : Fit Z K13.depth (fieldOf E)) (g : fieldOf D ∈ L.G) (g' : fieldOf E ∈ L.G)
    (hJ : localField Z.W₂ (fieldOf D) = localField Z.W₂ (fieldOf E)) (hR : ring E ⊆ onSphere O → ring E = ring D)
    {k : ℕ} (hk : RootK O k (fieldOf D) (rootOf D)) (hk' : RootK O k (fieldOf E) (rootOf E)) (h2 : picsOf L k D = picsOf L k E) : P2006.Twins V D E := by
  obtain ⟨-, e2, -, e4⟩ := L.same k _ _ hJ
  unfold picsOf at h2
  rw [← e2] at h2
  let b := pairBase D E
  have H : P227.Base K13.depth b Z.W₂ Z.A (L.O k (fieldOf D)) := by
    refine ⟨fun s C hC => ?_, fun s r => ?_, fun i s C hC => ?_, L.leB k _, ?_⟩
    · cases s with
      | zero => exact (P221.plan_caller_readout f.good.geo f.good.read f.good.ball depth_spec (by obtain ⟨R, r1, -⟩ := h.rooted; show (comparisonWalls (fieldOf D) (rootOf D)).isSome; rw [r1]; rfl) hC).2
      | succ s => exact (P221.plan_caller_readout f'.good.geo f'.good.read f'.good.ball depth_spec (by obtain ⟨R, r1, -⟩ := h'.rooted; show (comparisonWalls (fieldOf E) (rootOf E)).isSome; rw [r1]; rfl) hC).2
    · cases s <;> cases r
      exacts [rfl, hJ, hJ.symm, rfl]
    · cases s
      exacts [f.fine i _ C hC, f'.fine i _ C hC]
    · refine (L.finR k (fieldOf D)).subset ?_
      rintro _ ⟨s, C, hC, rfl⟩
      cases s with
      | zero => exact (L.pat _ g k _ C hk hC).2
      | succ s => have := (L.pat _ g' k _ C hk' hC).2; rwa [← e2, ← e4] at this
  have hp : P231.CopyPair Z.W₂ (b.scalar 0) (b.scalar 1) :=
    ⟨f.fair, f'.fair, L.walls _ g _ g' hJ false, L.walls _ g' _ g hJ.symm false, hJ, f.lift, f'.lift⟩
  have hm : RootsMeet Z.W₂ (b.scalar 0) (b.scalar 1) (b.roots 0) (b.roots 1) := by
    show ¬ ring E ⊆ onSphere Z.W₂ ∨ ring D = ring E
    rw [← imp_iff_not_or]
    exact fun hs => (hR (hs.trans (image_mono Z.le2))).symm
  intro n hn hi
  have hi' : closure (points (slotCaller K13.depth b 0 n).node.domain) ⊆ points V := hi
  have hn' : Present K13.depth b 0 n := hn.1
  have hne : (points (slotCaller K13.depth b 0 n).node.domain).Nonempty := by
    obtain ⟨n₀, t, a, X, hC, e⟩ := P231.slot_at hn'
    have hp := hC.present
    rw [e]
    rw [P231.caller_node hC.wall] at hp ⊢
    exact P231.node_nonempty h.fair (P231.occurs_of h.fair hC.wall hC.parity) t hp
  obtain ⟨x, hx⟩ := hne
  obtain ⟨m, m1, m2⟩ := partner_in (b := b) (s := 0) (s' := 1) H hp h'.rooted hm h2.subset subset_closure Z.cW Z.leW Z.near hn'
    (hi'.trans (subset_closure.trans Z.vw)) ⟨x, hx, hi' (subset_closure hx)⟩
  exact ⟨m, ⟨m1, fun e => hn.2 (m2.kind.trans e)⟩, m2⟩

/-! ### Classes -/

/-- One scale for the central rings of all copies (`P1896.exists_scale` for traces). -/
theorem exists_scale {ω : ℕ → K13.Data} (hT : ∀ s, Typ (ω s)) {M : ℕ} (c : ℕ → Fin M) (hc : ∀ s t, c s = c t → ring (ω s) ⊆ onSphere O → ring (ω s) = ring (ω t)) :
    ∃ k, ∀ s, RootK O k (fieldOf (ω s)) (rootOf (ω s)) := by
  have cen : ∀ s, ∃ R, comparisonWalls (fieldOf (ω s)) (rootOf (ω s)) = some R ∧ WallParity false R ∧ ring (ω s) = R.loop.trace := fun s => by
    obtain ⟨R, h1, h2⟩ := (hT s).rooted
    exact ⟨R, h1, h2, by unfold ring wallTrace; rw [h1]⟩
  choose R h1 h2 h3 using cen
  have one : ∀ s, ∃ k₀, ∀ k, k₀ ≤ k → ∀ U', Wide U' k (R s).loop := fun s => by
    have ho := P231.occurs_of (hT s).fair (h1 s) (h2 s)
    have hv := P202.valid_of ((hT s).fair.good.valid false) ho
    have hpole := ((hT s).fair.good.ok _ ho).1
    obtain ⟨x, hx, y, hy, hxy⟩ := P209.simple_trace_nontrivial hv.1
    cases x using OnePoint.rec with
    | infty => exact absurd hx hpole
    | coe x =>
      cases y using OnePoint.rec with
      | infty => exact absurd hy hpole
      | coe y => exact exists_wide_all ⟨x, y, fun e => hxy (by rw [e]), hx, hy⟩
  have cls : ∀ j : Fin M, ∃ k₀, ∀ k, k₀ ≤ k → ∀ s, c s = j → ∀ U' : Window, U' ≤ O → Wide U' k (R s).loop := fun j => by
    by_cases hj : ∃ s, c s = j ∧ ring (ω s) ⊆ onSphere O
    · obtain ⟨s, e, hs⟩ := hj
      obtain ⟨k₀, hk⟩ := one s
      exact ⟨k₀, fun k hk' t ht U' _ => wide_congr ((h3 s).symm.trans ((hc s t (e.trans ht.symm) hs).trans (h3 t))) (hk k hk' U')⟩
    · exact ⟨0, fun k _ s hs U' hU => Or.inl fun h => hj ⟨s, hs, (h3 s).subset.trans (h.trans (image_mono hU))⟩⟩
  choose k hk using cls
  exact ⟨Finset.univ.sup k, fun s => ⟨R s, h1 s, h2 s, fun U' hU => hk (c s) _ (Finset.le_sup (Finset.mem_univ _)) s rfl U' hU⟩⟩

/-- **Finitely many classes for V.** -/
theorem classes_at (Z : Geo O V) (L : P1896.Data Z K13.depth) {ω : ℕ → K13.Data} (hT : ∀ s, Typ (ω s)) (hf : ∀ s, Fit Z K13.depth (fieldOf (ω s))) (hG : ∀ s, fieldOf (ω s) ∈ L.G)
    {W : Window} (hK : P1552.Classes (K13.SameLocal W O) ω) : P1552.Classes (P2006.Twins V) ω := by
  obtain ⟨M, c, hc⟩ := hK
  have hR : ∀ s t, c s = c t → ring (ω s) ⊆ onSphere O → ring (ω s) = ring (ω t) := fun s t e => (hc s t e).1.2.1
  have hJ : ∀ s t, c s = c t → localField Z.W₂ (fieldOf (ω s)) = localField Z.W₂ (fieldOf (ω t)) := fun s t e => P223.localField_le Z.le2 (hc s t e).1.1
  obtain ⟨k, hk⟩ := exists_scale hT c hR
  have hfin : (⋃ s, L.R k (fieldOf (ω s))).Finite := union_finite c (fun s => L.finR k _) fun s t e => (L.same k _ _ (hJ s t e)).2.2.2
  refine P1896.classes_of_finite (R := P2006.Twins V) (fun s => (c s, picsOf L k (ω s))) ?_ fun s t e => ?_
  · refine (finite_univ.prod hfin.finite_subsets).subset ?_
    rintro _ ⟨s, rfl⟩
    refine ⟨mem_univ _, ?_⟩
    rintro _ ⟨C, h1, -, rfl⟩
    exact mem_iUnion.2 ⟨s, (L.pat _ (hG s) k _ C (hk s) h1).2⟩
  · obtain ⟨a1, a2⟩ := Prod.mk.inj e
    exact twins (hT s) (hT t) (hf s) (hf t) (hG s) (hG t) (hJ s t a1) (hR t s a1.symm) (hk s) (hk t) a2

/-! ### The law -/

/-- Windows between V and O. -/
theorem exists_geo (hV : P598.Inside V O) : Nonempty (Geo O V) := by
  have step : ∀ {Q : Window}, P598.Inside Q O → ∃ Q' : Window, P598.Inside Q' O ∧ closure (points Q) ⊆ points Q' := fun {Q} hQ => by
    obtain ⟨K, k1, k2, k3⟩ := exists_compact_between hQ.1 O.isOpen hQ.2
    have hs : closure (interior K) ⊆ K := closure_minimal interior_subset k1.isClosed
    exact ⟨⟨interior K, isOpen_interior⟩, ⟨k1.of_isClosed_subset isClosed_closure hs, hs.trans k3⟩, k2⟩
  obtain ⟨W, hW, h1⟩ := step hV
  obtain ⟨W₂, hW₂, h2⟩ := step hW
  obtain ⟨δ, hδ, h3⟩ := hV.1.exists_thickening_subset_open W.isOpen h1
  obtain ⟨m, ⟨A⟩⟩ := exists_balls hW.1 h2 hδ
  exact ⟨⟨W, W₂, h1, h2, hV.1, hW.1, hW₂, δ, fun x hx y hy => h3 (mem_thickening_iff.2 ⟨x, subset_closure hx, by rwa [dist_comm]⟩), m, A⟩⟩

/-- Almost every exploration, tidy or not, from an almost sure property of the auxiliary field. -/
theorem joint_ae (h0 : S02.CLE4SphereLaw) (h1 : S10.P6_1) (hm : S10.L6_8) (hF : I01.FieldInputMeasurable) {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface .free x)
    {q : Kernel SurfaceInput K13.Data} (hq : IsExploration q (I01.inputLaw x)) {R : AuxiliaryField → Prop} (hR : ∀ᵐ J ∂auxiliaryLaw, R J) :
    ∀ᵐ w ∂K13.jointInput x q, Typ w.2 ∧ R (fieldOf w.2) := by
  have iq := hq.markov
  have hin := hF .free Ω x hx .marks P1602.marks_ok
  have i0 := hin.1
  have ip : IsProbabilityMeasure (fieldInputLaw .marks x) := (Measure.isProbabilityMeasure_map_iff hin.2.2.1).2 i0
  have i2 := K13.surface_finite hx
  have e := P599.map_compProd_pull (fieldInputLaw .marks x) (q.comap Prod.fst measurable_fst) q measurable_fst.aemeasurable
    (ae_of_all _ fun u => rfl)
  have h : ∀ᵐ r ∂(I01.inputLaw x ⊗ₘ q), K13.Realizes r.1 r.2 ∧ (Good r.2.1.1.1 ∧ P231.Fair r.2.1.1.1 ∧ R r.2.1.1.1) :=
    hq.shown.and (P1853.field_ae h0 h1 ((good_ae h0 h1 hm).and ((P231.ae_fair P201.U6_1a_new h1.1 h1.2.1).and hR)) (K13.surface_onSphere hx) hq)
  rw [← P1868.inputLaw_fst hF hx, ← e] at h
  have h' := ae_of_ae_map (f := fun s : P1868.Full => (s.1.1,s.2)) (by fun_prop) h
  filter_upwards [h'] with w ⟨a1, a2, a3, a4⟩
  obtain ⟨S, c1, c2, -⟩ := a1.central
  exact ⟨⟨a2, a3, S, c1, c2⟩, a4⟩

/-- **`P2006.Gap4`.** -/
theorem Gap4_of (h0 : CriticalFK.S02.CLE4SphereLaw) (h1 : CriticalFK.S10.P6_1) (hm : CriticalFK.S10.L6_8) (hF : CriticalFK.I01.FieldInputMeasurable) :
    CriticalFK.P2006.Gap4 := by
  intro V O hVO hO Ω _ x T F B hb q hq U hU κ hκ hK
  have hin := hF .free Ω x hb.1 .marks P1602.marks_ok
  have i0 := hin.1
  have i1 : IsProbabilityMeasure (fieldInputLaw .marks x) := (Measure.isProbabilityMeasure_map_iff hin.2.2.1).2 i0
  have i2 := hq.markov
  have i3 := hκ.1
  obtain ⟨Z⟩ := exists_geo hVO
  obtain ⟨L⟩ := exists_data h0 h1 hm (P1628.U6_1f_measurability_of h1.1) Z depth_spec
  have h2 := joint_ae h0 h1 hm hF hb.1 hq ((fit_ae h0 h1 hm Z K13.depth).and L.ae)
  intro i4 a
  have h3 := P1552.copies_all_ae (K13.jointInput x q) κ (P1552.localPool_measurable U) h2
  filter_upwards [h3, @hK i4] with l l1 l2
  filter_upwards [l1, l2] with ω m1 m2 hOU
  refine ⟨fun s => (m1 s).1.few hVO, ?_⟩
  exact classes_at Z L (ω := fun s => (ω s).2) (fun s => (m1 s).1) (fun s => (m1 s).2.1) (fun s => (m1 s).2.2) (m2 V O hVO hOU hO)

end CriticalFK.P2075
#print axioms CriticalFK.P2075.Gap4_of
