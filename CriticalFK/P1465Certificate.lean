import CriticalFK.P570Upper
import CriticalFK.P373Certificate
import CriticalFK.P896Gap1
import CriticalFK.I01DefsActualSupport

/-! P1465: a protected certificate of an ordinary extraction is a statement about the upper profiles of the
countable tests with two ports and one confinement, and only of those supported in a fixed open set B. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1465
open I01

/-- Two ports and one confinement. -/
def endTest (c : RegionCode × RegionCode × RegionCode) : ℕ :=
  P570.visitTest 1 (fun i => if i = 0 then c.1 else c.2.1) (fun _ => c.2.2) c.2.2

theorem endTest_confinement (c : RegionCode × RegionCode × RegionCode) (k : ℕ) :
    (tests (endTest c) k).confinement = region c.2.2 (P570.slack k) := by
  have h : testCode (endTest c) = P570.visitCode 1 (fun i => if i = 0 then c.1 else c.2.1) (fun _ => c.2.2) c.2.2 := by
    simp [testCode, endTest, P570.visitTest]
  rw [tests, h]; rfl

/-- One buffer of the confinement with room for its closure puts the support into B. -/
theorem endTest_support {c : RegionCode × RegionCode × RegionCode} {B : Set ℂ} {k : ℕ}
    (h : ∀ z ∈ region c.2.2 (P570.slack k), ∀ y, dist y z < P570.slack k → y ∈ pt '' B) :
    testSupport (endTest c) ⊆ B := by
  intro z hz
  have h1 : z ∈ closure (pt ⁻¹' (tests (endTest c) k).confinement) := mem_iInter.1 hz k
  have h2 : pt z ∈ closure (tests (endTest c) k).confinement :=
    (OnePoint.continuous_coe.closure_preimage_subset _) h1
  rw [endTest_confinement] at h2
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 h2 _ (P570.slack_pos k)
  obtain ⟨u, hu, he⟩ := h y hy _ hd
  rwa [← OnePoint.coe_injective he]

variable {Ω : Type} [MeasurableSpace Ω]

/-- The code c surrounds the two ends and the protection. -/
def Around (c : RegionCode × RegionCode × RegionCode) (K : Set prototypeChart.1) (a b : prototypeChart.1) : Prop :=
  P502.chartEmbedding prototypeChart a ∈ region c.1 0 ∧ P502.chartEmbedding prototypeChart b ∈ region c.2.1 0 ∧
    P502.chartEmbedding prototypeChart '' K ⊆ region c.2.2 0

theorem profile_le {x : OrdinaryData Ω} {ξ : ℝ} {i : ℤ} {ω : Ω} {K : Set prototypeChart.1} {a b : prototypeChart.1}
    {t : ℝ≥0} (h : P373.EndRealized (x.passage ξ i) ω K a b t) {c : RegionCode × RegionCode × RegionCode}
    (hc : Around c K a b) : (ordinaryProfiles x ξ i ω).2 (endTest c) ≤ t := by
  have hem := P502.chartEmbedding_open prototypeChart
  refine iSup_le fun k => ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
  have hs := (P570.slack_pos k).le
  obtain ⟨e0, he0, h0⟩ := Metric.isOpen_iff.1 ((P571.region_open c.1 (P570.slack k)).preimage hem.continuous) a
    (P571.region_mono _ hs hc.1)
  obtain ⟨e1, he1, h1⟩ := Metric.isOpen_iff.1 ((P571.region_open c.2.1 (P570.slack k)).preimage hem.continuous) b
    (P571.region_mono _ hs hc.2.1)
  have hV := (P571.region_open c.2.2 (P570.slack k)).preimage hem.continuous
  refine limsup_le_of_le (by isBoundedDefault) ((h _ hV (fun z hz => P571.region_mono _ hs (hc.2.2 ⟨z, hz, rfl⟩))
    ⟨min e0 e1, (lt_min he0 he1).le⟩ η (lt_min he0 he1) hη).mono ?_)
  rintro j ⟨w, hw, d0, d1, -, ⟨p1, p2, p3⟩, -⟩
  have hw' : walkAvailable (x.finite i j ω).2.1 w prototypeChart := hw
  have hp1 : walkAvailable (x.finite i j ω).2.1 (w.part 0 w.steps.length) prototypeChart := p1
  have q0 : walkDraw (x.finite i j ω).2.1 (w.part 0 w.steps.length) prototypeChart 0 =
      walkVertex (x.finite i j ω).2.1 w prototypeChart 0 := by
    rw [P896.walkDraw_part hw' (Nat.zero_le _) le_rfl, P896.cutTime_zero, P896.walkVertex_eq]
  have q1 : walkDraw (x.finite i j ω).2.1 (w.part 0 w.steps.length) prototypeChart 1 =
      walkVertex (x.finite i j ω).2.1 w prototypeChart w.steps.length := by
    rw [P896.walkDraw_part hw' (Nat.zero_le _) le_rfl, P896.cutTime_one, P896.walkVertex_eq]
  have hin (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      walkPoint (x.finite i j ω).2.1 (w.part 0 w.steps.length) s ∈ region c.2.2 (P570.slack k) := by
    rw [← P570.read_draw hp1 hs, P570.read, IccExtend_of_mem _ _ hs]
    exact p2 ⟨_, rfl⟩
  refine (P570.value_le (w := w.part 0 w.steps.length) hp1.1 ((P570.reads_iff _ _ _ _ k _).2
    ((P570.accepts_iff _ _ _ _ k _).2 ⟨fun n => (n : ℝ), fun n _ => by push_cast; linarith, fun n hn => ?_, hin,
      fun n hn s hs => hin s ?_⟩))).trans p3
  · have hn' : n = 0 ∨ n = 1 := by omega
    rcases hn' with rfl | rfl
    · refine ⟨by simp, ?_⟩
      have h3 : walkVertex (x.finite i j ω).2.1 w prototypeChart 0 ∈ Metric.ball a e0 :=
        lt_of_lt_of_le d0 (min_le_left _ _)
      have h4 := h0 h3
      rw [← q0] at h4
      have h5 := P570.read_draw hp1 (s := ((0 : ℕ) : ℝ)) (by simp)
      rw [← h5, P570.read, IccExtend_of_mem _ _ (by simp)]
      simpa using h4
    · refine ⟨by simp, ?_⟩
      have h3 : walkVertex (x.finite i j ω).2.1 w prototypeChart w.steps.length ∈ Metric.ball b e1 :=
        lt_of_lt_of_le d1 (min_le_right _ _)
      have h4 := h1 h3
      rw [← q1] at h4
      have h5 := P570.read_draw hp1 (s := ((1 : ℕ) : ℝ)) (by simp)
      rw [← h5, P570.read, IccExtend_of_mem _ _ (by simp)]
      simpa using h4
  · obtain rfl : n = 0 := by omega
    simpa using hs

theorem realized_of_profiles {x : OrdinaryData Ω} (hx : ∀ j, 0 < x.unit j) {ξ : ℝ} {i : ℤ} {ω : Ω}
    (hn : x.NormalizedComparison i ω) {B K : Set prototypeChart.1} (hB : IsOpen B) (hK : IsCompact K) (hKB : K ⊆ B)
    {a b : prototypeChart.1} {t : ℝ≥0}
    (h : ∀ c, testSupport (endTest c) ⊆ Subtype.val '' B → Around c K a b →
      (ordinaryProfiles x ξ i ω).2 (endTest c) ≤ t) :
    P373.EndRealized (x.passage ξ i) ω K a b t := by
  have hem := P502.chartEmbedding_open prototypeChart
  intro V hV hKV ε η hε hη
  have hεR : (0 : ℝ) < ε := hε
  obtain ⟨A0, hA0, hA0'⟩ := P570.code_margin (isCompact_singleton (x := P502.chartEmbedding prototypeChart a))
    (hem.isOpenMap _ (Metric.isOpen_ball (x := a) (ε := (ε : ℝ))))
    (singleton_subset_iff.2 ⟨a, Metric.mem_ball_self hεR, rfl⟩)
  obtain ⟨A1, hA1, hA1'⟩ := P570.code_margin (isCompact_singleton (x := P502.chartEmbedding prototypeChart b))
    (hem.isOpenMap _ (Metric.isOpen_ball (x := b) (ε := (ε : ℝ))))
    (singleton_subset_iff.2 ⟨b, Metric.mem_ball_self hεR, rfl⟩)
  obtain ⟨C, hC, hC'⟩ := P570.code_margin (hK.image hem.continuous) (hem.isOpenMap _ (hV.inter hB))
    (image_mono (subset_inter hKV hKB))
  obtain ⟨k, hk0, hk1, hkC⟩ := (hA0'.and (hA1'.and hC')).exists
  have hsup : testSupport (endTest (A0, A1, C)) ⊆ Subtype.val '' B := by
    refine endTest_support (k := k) fun z hz y hy => ?_
    obtain ⟨u, hu, rfl⟩ := hkC z hz y hy
    exact ⟨u.1, ⟨u, hu.2, rfl⟩, rfl⟩
  have hval := h _ hsup ⟨hA0 rfl, hA1 rfl, hC⟩
  have hlim : limsup (fun j => (x.observations ξ i ω).value j (endTest (A0, A1, C)) k) atTop < (t : ℝ≥0∞) + η :=
    (le_iSup (fun k => limsup (fun j => (x.observations ξ i ω).value j (endTest (A0, A1, C)) k) atTop) k).trans_lt
      (hval.trans_lt (ENNReal.lt_add_right ENNReal.coe_ne_top (ENNReal.coe_ne_zero.2 hη.ne')))
  filter_upwards [eventually_lt_of_limsup_lt hlim, P570.fine_eventually hn (P570.slack_pos k)] with j hj hfine
  obtain ⟨w, w1, w2, w3⟩ := P570.lt_value hj
  obtain ⟨τ, τ1, τ2, -, τ4⟩ := (P570.accepts_iff _ _ _ _ k _).1 w2.1
  obtain ⟨w', a1, a2, σ, -, s2, s3, s4, s5⟩ := P570.subwalk w1 (P570.slack_pos k) hfine one_pos
    (τ := fun l : Fin 2 => τ l.val) (fun a b hab => (hab.eq_or_lt).elim (fun h => h ▸ le_rfl)
      fun h => (P570.step_lt τ1 h (Nat.lt_succ_iff.1 b.2)).le) (fun l => (τ2 l.val (Nat.lt_succ_iff.1 l.2)).1)
  have htube (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      walkPoint (x.finite i j ω).2.1 w' s ∈ P502.chartEmbedding prototypeChart '' (V ∩ B) := by
    obtain ⟨u, hu, hd⟩ := s5 0 s (by
      change s ∈ Icc (σ 0) (σ (Fin.last 1))
      rw [s2, s3]; exact hs)
    exact hkC _ (τ4 0 one_pos u hu) _ hd
  have hav : walkAvailable (x.finite i j ω).2.1 w' prototypeChart :=
    P570.available_of a1 fun s hs => image_subset_range _ _ (htube s hs)
  have hdraw (s : unitInterval) : P502.chartEmbedding prototypeChart
      (walkDraw (x.finite i j ω).2.1 w' prototypeChart s) = walkPoint (x.finite i j ω).2.1 w' s := by
    rw [P502.walkDraw_embedded, dite_eq_left hav.2]
  have hrange : range (walkDraw (x.finite i j ω).2.1 w' prototypeChart) ⊆ V := by
    rintro _ ⟨s, rfl⟩
    obtain ⟨z, hz, he⟩ := htube s s.2
    rw [← hdraw s] at he
    exact hem.injective he ▸ hz.1
  obtain ⟨g0, g1, g2, -, -⟩ := P896.Gap1_of _ _ _ _ hav
  have e0 : dist (walkDraw (x.finite i j ω).2.1 w' prototypeChart 0) a < ε := by
    have h1 := hk0 _ (τ2 0 (Nat.zero_le _)).2 _ (s4 0)
    obtain ⟨z, hz, he⟩ := h1
    rw [s2, show (0 : ℝ) = ((0 : unitInterval) : ℝ) from rfl, ← hdraw 0] at he
    exact hem.injective he ▸ hz
  have e1 : dist (walkDraw (x.finite i j ω).2.1 w' prototypeChart 1) b < ε := by
    have h1 := hk1 _ (τ2 1 le_rfl).2 _ (s4 1)
    obtain ⟨z, hz, he⟩ := h1
    rw [show (1 : Fin 2) = Fin.last 1 from rfl, s3, show (1 : ℝ) = ((1 : unitInterval) : ℝ) from rfl, ← hdraw 1] at he
    exact hem.injective he ▸ hz
  have hcost0 (n : ℕ) (hn : n ≤ w'.steps.length) : (x.passage ξ i).cost ω j (w'.part n n) ≤ η := by
    have h1 : (w'.part n n).steps.length = 0 := by rw [(g2 n n le_rfl hn).2.1]; exact Nat.sub_self n
    have h2 : (x.passage ξ i).cost ω j (w'.part n n) = 0 := by
      change ENNReal.ofReal (((w'.part n n).steps.length : ℝ) / _) = 0
      rw [h1]; simp
    rw [h2]; exact zero_le
  have p00 := g2 0 0 le_rfl (Nat.zero_le _)
  have p01 := g2 0 w'.steps.length (Nat.zero_le _) le_rfl
  have p11 := g2 w'.steps.length w'.steps.length le_rfl le_rfl
  refine ⟨w', hav, ?_, ?_, ⟨p00.1, p00.2.2.2.2.trans hrange, hcost0 _ (Nat.zero_le _)⟩,
    ⟨p01.1, p01.2.2.2.2.trans hrange, ?_⟩, ⟨p11.1, p11.2.2.2.2.trans hrange, hcost0 _ le_rfl⟩⟩
  · change dist (walkVertex (x.finite i j ω).2.1 w' prototypeChart 0) a < ε
    rw [g0]; exact e0
  · change dist (walkVertex (x.finite i j ω).2.1 w' prototypeChart w'.steps.length) b < ε
    rw [g1]; exact e1
  · refine (P570.cost_mono hx ξ i ω j ?_).trans w3.le
    exact (p01.2.1.le.trans (Nat.sub_le _ _)).trans a2

theorem certificate_iff_profiles {x : OrdinaryData Ω} (hx : ∀ j, 0 < x.unit j) {ξ : ℝ} {i : ℤ} {ω : Ω}
    (hn : x.NormalizedComparison i ω) {B K : Set prototypeChart.1} (hB : IsOpen B) (hK : IsCompact K) (hKB : K ⊆ B)
    {a b : prototypeChart.1} (ha : a ∈ K) (hb : b ∈ K) (t : ℝ≥0) :
    S17.ProtectedCertificate (x.passage ξ i) ω K a b t ↔
      ∀ c, testSupport (endTest c) ⊆ Subtype.val '' B → Around c K a b →
        (ordinaryProfiles x ξ i ω).2 (endTest c) ≤ t := by
  rw [P373.certificate_iff]
  exact ⟨fun h c _ hc => profile_le h.2.2.2 hc,
    fun h => ⟨hK, ha, hb, realized_of_profiles hx hn hB hK hKB h⟩⟩

end CriticalFK.P1465

#print axioms CriticalFK.P1465.certificate_iff_profiles
