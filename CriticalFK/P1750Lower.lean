import CriticalFK.P1743
import CriticalFK.P1746Shell
import CriticalFK.P366Walk
import CriticalFK.P557Test

/-! P1750, lower readings (p. 157): one test in the band between the prototype band and the wider one. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1750
open I01 S17 P546 P1743 P1746

variable {Ω : Type} [MeasurableSpace Ω]

/-- The regularized value of a test, and its profile. -/
abbrev val (x : OrdinaryData Ω) (ξ : ℝ) (i : ℤ) (ω : Ω) (j q k : ℕ) : ℝ≥0∞ := (x.observations ξ i ω).value j q k

abbrev prof (x : OrdinaryData Ω) (ξ : ℝ) (i : ℤ) (ω : Ω) (q : ℕ) : ℝ≥0∞ := (ordinaryProfiles x ξ i ω).1 q

/-- The last clause of `IsOrdinaryExtraction` at one sample. -/
def Limits (x : OrdinaryData Ω) (ξ : ℝ) (i : ℤ) (ω : Ω) : Prop :=
  ∀ q k, Tendsto (fun j => val x ξ i ω j q k) atTop (𝓝 (liminf (fun j => val x ξ i ω j q k) atTop))

theorem lim_le_prof (x : OrdinaryData Ω) (ξ : ℝ) (i : ℤ) (ω : Ω) (q k : ℕ) :
    liminf (fun j => val x ξ i ω j q k) atTop ≤ prof x ξ i ω q :=
  le_iSup (fun k => liminf (fun j => val x ξ i ω j q k) atTop) k

theorem tests_code {q : ℕ} {c₀ c₁ c : RegionCode} (h : testCode q = ([c₀, c₁], c, [])) (k : ℕ) :
    tests q k = tests (P571.portTest c₀ c₁ c) k := by
  rw [tests, tests, h, P571.portTest_code]

/-- An available walk which the test reads bounds the value. -/
theorem val_le {x : OrdinaryData Ω} {ξ : ℝ} {i : ℤ} {ω : Ω} {j q k : ℕ} {c₀ c₁ c : RegionCode}
    (hq : testCode q = ([c₀, c₁], c, [])) {w : WalkCode} (hw : (x.passage ξ i).available ω j w)
    (h0 : P502.chartEmbedding prototypeChart ((x.passage ξ i).draw ω j w 0) ∈ region c₀ (1 / ((k : ℝ) + 1)))
    (h1 : P502.chartEmbedding prototypeChart ((x.passage ξ i).draw ω j w 1) ∈ region c₁ (1 / ((k : ℝ) + 1)))
    (h : ∀ t, P502.chartEmbedding prototypeChart ((x.passage ξ i).draw ω j w t) ∈ region c (1 / ((k : ℝ) + 1))) :
    val x ξ i ω j q k ≤ (x.passage ξ i).cost ω j w := by
  have hav : walkAvailable (x.finite i j ω).2.1 w prototypeChart := hw
  have hread : w ∈ (x.observations ξ i ω).test j q k := by
    refine ⟨hav.1, ?_⟩
    rw [tests_code hq]
    refine reads_of ?_ ?_ fun s hs => ?_
    · have := draw_point hav 0
      rw [show ((0 : unitInterval) : ℝ) = 0 from rfl] at this
      rw [← this]; exact h0
    · have := draw_point hav 1
      rw [show ((1 : unitInterval) : ℝ) = 1 from rfl] at this
      rw [← this]; exact h1
    · rw [show walkPoint (x.finite i j ω).2.1 w s = _ from (draw_point hav ⟨s, hs⟩).symm]
      exact h _
  exact iInf_le (fun w : (x.observations ξ i ω).test j q k => (x.observations ξ i ω).cost j q w.val) ⟨w, hread⟩

/-- A small value gives an available walk of whole edges with ends near the ports. -/
theorem walk_of_val {x : OrdinaryData Ω} {ξ : ℝ} {i : ℤ} {ω : Ω} {q k : ℕ} {c₀ c₁ c : RegionCode}
    (hq : testCode q = ([c₀, c₁], c, [])) (hE : OrderedWalkLaws (x.passage ξ i))
    (hpu : (x.passage ξ i).PositiveUnits) (hmesh : LocalEdgeMesh (x.passage ξ i) ω)
    {A B V : Set prototypeChart.1} (hA : IsCompact A) (hB : IsCompact B)
    (h0 : region c₀ (1 / ((k : ℝ) + 1)) ⊆ P502.chartEmbedding prototypeChart '' A)
    (h1 : region c₁ (1 / ((k : ℝ) + 1)) ⊆ P502.chartEmbedding prototypeChart '' B)
    (h : region c (1 / ((k : ℝ) + 1)) ⊆ P502.chartEmbedding prototypeChart '' V) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ s : ℝ≥0∞, val x ξ i ω j q k < s → ∃ w, (x.passage ξ i).available ω j w ∧
      (∃ a ∈ A, dist ((x.passage ξ i).draw ω j w 0) a ≤ ε) ∧ (∃ b ∈ B, dist ((x.passage ξ i).draw ω j w 1) b ≤ ε) ∧
      range ((x.passage ξ i).draw ω j w) ⊆ V ∧ (x.passage ξ i).cost ω j w < s := by
  have hc := P502.chartEmbedding_open prototypeChart
  filter_upwards [hmesh (A ∪ B) (hA.union hB) ε hε] with j hm s hs
  obtain ⟨⟨w, hwv, hwr⟩, hwc⟩ := iInf_lt_iff.1 hs
  rw [tests_code hq] at hwr
  obtain ⟨u, v, huv, hu, hv, hall⟩ := of_reads hwr
  have hav : walkAvailable (x.finite i j ω).2.1 w prototypeChart :=
    available_of hwv fun s => image_subset_range _ _ (h (hall s))
  have back : ∀ {S : Set prototypeChart.1} {s : unitInterval}, walkPoint (x.finite i j ω).2.1 w s ∈
      P502.chartEmbedding prototypeChart '' S → walkDraw (x.finite i j ω).2.1 w prototypeChart s ∈ S := by
    rintro S s ⟨z, hz, hzs⟩
    exact hc.injective (hzs.trans (draw_point hav s).symm) ▸ hz
  obtain ⟨w', g1, g2, g3, g4, g5⟩ := trim hE hpu (ω := ω) (j := j) (w := w) hav hε.le (hm w hav) huv
    (back (h0 hu)) (back (h1 hv))
  refine ⟨w', g1, ⟨_, back (h0 hu), g2⟩, ⟨_, back (h1 hv), g3⟩, g4.trans ?_, g5.trans_lt hwc⟩
  rintro _ ⟨s, rfl⟩
  exact back (h (hall s))

/-- The test of the lower readings. -/
structure LowerTest (c₀ c₁ c : RegionCode) (k₀ : ℕ) : Prop where
  start : pt '' {w : ℂ | 65/100 ≤ dist w 10 ∧ dist w 10 ≤ 9/10} ⊆ region c₀ 0
  stop : pt '' {w : ℂ | 21/10 ≤ dist w 10 ∧ dist w 10 ≤ 235/100} ⊆ region c₁ 0
  band : pt '' {w : ℂ | 65/100 ≤ dist w 10 ∧ dist w 10 ≤ 235/100} ⊆ region c 0
  start' : ∀ k, k₀ ≤ k → region c₀ (1 / ((k : ℝ) + 1)) ⊆ pt '' {w : ℂ | 6/10 < dist w 10 ∧ dist w 10 < 95/100}
  stop' : ∀ k, k₀ ≤ k → region c₁ (1 / ((k : ℝ) + 1)) ⊆ pt '' {w : ℂ | 205/100 < dist w 10 ∧ dist w 10 < 24/10}
  band' : ∀ k, k₀ ≤ k → region c (1 / ((k : ℝ) + 1)) ⊆ pt '' {w : ℂ | 6/10 < dist w 10 ∧ dist w 10 < 24/10}

theorem exists_lowerTest : ∃ c₀ c₁ c k₀, LowerTest c₀ c₁ c k₀ := by
  obtain ⟨c₀, k1, h1, h1'⟩ := P557.code_between (a := 65/100) (b := 9/10) (a' := 6/10) (b' := 95/100) (by norm_num) (by norm_num)
  obtain ⟨c₁, k2, h2, h2'⟩ := P557.code_between (a := 21/10) (b := 235/100) (a' := 205/100) (b' := 24/10) (by norm_num) (by norm_num)
  obtain ⟨c, k3, h3, h3'⟩ := P557.code_between (a := 65/100) (b := 235/100) (a' := 6/10) (b' := 24/10) (by norm_num) (by norm_num)
  exact ⟨c₀, c₁, c, max k1 (max k2 k3), h1, h2, h3, fun k hk => h1' k (by omega), fun k hk => h2' k (by omega),
    fun k hk => h3' k (by omega)⟩

variable {c₀ c₁ c : RegionCode} {k₀ : ℕ}

theorem LowerTest.support (h : LowerTest c₀ c₁ c k₀) : testSupport (P571.portTest c₀ c₁ c) ⊆ trialBand := by
  refine (iInter_subset _ k₀).trans (closure_minimal (fun w hw => ?_) (P557.norm_ring_compact (3/5) (9/2)).isClosed)
  have h1 : pt w ∈ region c (1 / ((k₀ : ℝ) + 1)) := by
    have : pt w ∈ (tests (P571.portTest c₀ c₁ c) k₀).confinement := hw
    rwa [tests, P571.portTest_code] at this
  have h2 := P557.pt_mem_image.1 (h.band' k₀ le_rfl h1)
  exact ⟨by linarith [h2.1], by linarith [h2.2]⟩

/-- Rings around the prototype centre inside the chart. -/
theorem ring_chart {w : ℂ} (h : dist w 10 ≤ 4) : w ∈ (prototypeChart.1 : Set ℂ) :=
  P546.band.2.2.2 (by simpa [shellGeometry, prototypeShell] using h)

def ringSet (a b : ℝ) : Set prototypeChart.1 := {z | a ≤ dist z.1 10 ∧ dist z.1 10 ≤ b}

theorem ringSet_compact {a b : ℝ} (hb : b ≤ 4) : IsCompact (ringSet a b) :=
  Topology.IsInducing.subtypeVal.isCompact_preimage' (P557.norm_ring_compact a b)
    fun w hw => ⟨⟨w, ring_chart (hw.2.trans hb)⟩, rfl⟩

theorem ring_image {a b a' b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') (hb' : b' ≤ 4) :
    pt '' {w : ℂ | a < dist w 10 ∧ dist w 10 < b} ⊆ P502.chartEmbedding prototypeChart '' ringSet a' b' := by
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨⟨w, ring_chart (hw.2.le.trans (hb.trans hb'))⟩, ⟨ha.trans hw.1.le, hw.2.le.trans hb⟩, rfl⟩

/-- Prototype side: every cheap walk of the test contains a traversal of the prototype band. -/
theorem LowerTest.crosses (h : LowerTest c₀ c₁ c k₀) {x : OrdinaryData Ω} {ξ : ℝ} {i : ℤ} {ω : Ω}
    (hE : OrderedWalkLaws (x.passage ξ i)) (hpu : (x.passage ξ i).PositiveUnits)
    (hmesh : LocalEdgeMesh (x.passage ξ i) ω) (hlim : Limits x ξ i ω) {k : ℝ}
    (hk : prof x ξ i ω (P571.portTest c₀ c₁ c) < ENNReal.ofReal k) :
    ω ∉ LowerPrototype (x.passage ξ) shellGeometry prototypeShell k i := by
  set q := P571.portTest c₀ c₁ c with hq
  have hcode : testCode q = ([c₀, c₁], c, []) := P571.portTest_code c₀ c₁ c
  have hle : ∀ᶠ j in atTop, normalizedTraversal (x.passage ξ i) shellGeometry prototypeShell j ω ≤ val x ξ i ω j q k₀ := by
    have hV := ringSet_compact (a := 6/10) (b := 24/10) (by norm_num)
    have hm2 := within_mesh hE hmesh hV (1/100) (by norm_num)
    filter_upwards [walk_of_val hcode hE hpu hmesh (ringSet_compact (a := 6/10) (b := 95/100) (by norm_num))
      (ringSet_compact (a := 205/100) (b := 24/10) (by norm_num))
      ((h.start' k₀ le_rfl).trans (ring_image le_rfl le_rfl (by norm_num)))
      ((h.stop' k₀ le_rfl).trans (ring_image le_rfl le_rfl (by norm_num)))
      ((h.band' k₀ le_rfl).trans (ring_image le_rfl le_rfl (by norm_num))) (show (0 : ℝ) < 1/100 by norm_num), hm2]
      with j hj hm
    refine le_of_forall_gt fun s hs => ?_
    obtain ⟨w, hw, ⟨a, ha, hwa⟩, ⟨b, hb, hwb⟩, hwV, hwc⟩ := hj s hs
    have hw' : (within (x.passage ξ i) fun _ _ => ringSet (6/10) (24/10)).available ω j w := ⟨hw, hwV⟩
    obtain ⟨v0, v1, L, -⟩ := hE.1 ω j w hw
    have da : dist ((x.passage ξ i).draw ω j w 0).1 10 ≤ 1 := by
      have := dist_triangle ((x.passage ξ i).draw ω j w 0).1 a.1 10
      have h2 : dist ((x.passage ξ i).draw ω j w 0).1 a.1 ≤ 1/100 := hwa
      linarith [ha.2]
    have db : 2 ≤ dist ((x.passage ξ i).draw ω j w 1).1 10 := by
      have := dist_triangle_left b.1 10 ((x.passage ξ i).draw ω j w 1).1
      have h2 : dist ((x.passage ξ i).draw ω j w 1).1 b.1 ≤ 1/100 := hwb
      linarith [hb.1]
    obtain ⟨a', b', -, h2, h3, h4⟩ := P366.traversal_inside (within_laws hE) shellGeometry_valid
      (s := prototypeShell) (by norm_num [prototypeShell]) hw' hm (by norm_num [shellGeometry, prototypeShell])
      (Nat.zero_le _) le_rfl
      (by change dist ((x.passage ξ i).vertex ω j w 0).1 _ ≤ _
          rw [v0]; simpa [shellGeometry, prototypeShell] using da)
      (by change _ ≤ dist ((x.passage ξ i).vertex ω j w ((x.passage ξ i).edges ω j w)).1 _
          rw [v1]; simpa [shellGeometry, prototypeShell] using db)
    obtain ⟨l1, l2, -⟩ := L a' b' h2 h3
    refine lt_of_le_of_lt ?_ hwc
    have hden := hpu j
    rw [normalizedTraversal, PassageData.cost, ENNReal.ofReal_div_of_pos hden]
    refine ENNReal.div_le_div_right ?_ _
    refine (traversalCost_le (x.passage ξ i) ω j shellGeometry prototypeShell _ l1 h4).trans ?_
    rw [l2, ENNReal.ofReal_natCast]
    have h3' : b' ≤ (x.passage ξ i).edges ω j w := h3
    exact_mod_cast (by omega : b' - a' ≤ (x.passage ξ i).edges ω j w)
  intro hω
  have h1 : ENNReal.ofReal k ≤ limsup (fun j => normalizedTraversal (x.passage ξ i) shellGeometry prototypeShell j ω) atTop := hω
  have h2 := (limsup_le_limsup hle).trans (hlim q k₀).limsup_eq.le
  exact absurd (h1.trans (h2.trans (lim_le_prof x ξ i ω q k₀))) (not_le.2 hk)

/-- The regions of a moved two-port test. -/
theorem moved_code {z a : ℂ} {q q' : ℕ} (hq : testCode q = ([c₀, c₁], c, [])) (h : TestInto z a (testCode q) (testCode q')) :
    ∃ c₀' c₁' c', testCode q' = ([c₀', c₁'], c', []) ∧ RegionInto z a c₀ c₀' ∧ RegionInto z a c₁ c₁' ∧ RegionInto z a c c' := by
  rw [hq] at h
  obtain ⟨h1, h2, h3⟩ := h
  rcases hcode : testCode q' with ⟨ports, conf, subs⟩
  rw [hcode] at h1 h2 h3
  cases h3
  obtain ⟨c₀', rest, h4, h5, rfl⟩ := List.forall₂_cons_left_iff.1 h1
  obtain ⟨c₁', rest', h6, h7, rfl⟩ := List.forall₂_cons_left_iff.1 h5
  cases h7
  exact ⟨c₀', c₁', conf, rfl, h4, h6, h2⟩

theorem RegionInto.zero {z a : ℂ} {c c' : RegionCode} (h : RegionInto z a c c') {w : ℂ} (hw : pt w ∈ region c 0) :
    pt (z + a * w) ∈ region c' 0 := by
  obtain ⟨l, hl⟩ := h
  exact hl w (P571.region_mono c (by positivity) hw)

/-- The shift from coordinates around 0 to coordinates around 10. -/
theorem shell_chart (e : S15.GridCode) (w : ℂ) :
    (actualShell e).center - (actualShell e).radius * 10 + (actualShell e).radius * (10 + w) = chart e w := by
  unfold chart; ring

/-- Shell side: the moved test reads every traversal of the wide band. -/
theorem LowerTest.shell (h : LowerTest c₀ c₁ c k₀) {x : OrdinaryData Ω} {ξ : ℝ} {ω : Ω} (hlim : Limits x ξ 0 ω)
    {k : ℝ} (e : S15.GridCode)
    (hk : ENNReal.ofReal k ≤ movedTest ((actualShell e).center - (actualShell e).radius * 10) (actualShell e).radius
      (prof x ξ 0 ω) (P571.portTest c₀ c₁ c) / ENNReal.ofReal (S18.weight ξ (actualShell e).label)) :
    LowerShell (x.passage ξ 0) ω wideGeometry (actualShell e) k ξ := by
  intro ε hε
  have hu := P1746.weight_pos ξ (actualShell e).label
  set u := S18.weight ξ (actualShell e).label
  rcases le_or_gt (k * u - ε) 0 with hneg | hpos
  · exact Eventually.of_forall fun j w _ _ => by rw [ENNReal.ofReal_of_nonpos hneg]; exact bot_le
  have hk0 : 0 ≤ k := by
    by_contra hc; have := mul_neg_of_neg_of_pos (not_le.1 hc) hu; linarith
  rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hu).ne') (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul hk0] at hk
  have hlt := ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith : k * u - ε < k * u)).trans_le hk
  simp only [movedTest, lt_iSup_iff] at hlt
  obtain ⟨q', hq', hlt⟩ := hlt
  obtain ⟨l, hl⟩ := lt_iSup_iff.1 (show _ < ⨆ l, liminf (fun j => val x ξ 0 ω j q' l) atTop from hlt)
  obtain ⟨c₀', c₁', c', hcode, i0, i1, i2⟩ := moved_code (P571.portTest_code c₀ c₁ c) hq'
  filter_upwards [(hlim q' l).eventually (lt_mem_nhds hl)] with j hj w hw hT
  refine hj.le.trans (val_le hcode hw ?_ ?_ fun t => ?_)
  all_goals
    have hr := radius_pos e
    have into : ∀ {d d' : RegionCode} {S : Set ℂ}, RegionInto ((actualShell e).center - (actualShell e).radius * 10)
        (actualShell e).radius d d' → pt '' S ⊆ region d 0 → ∀ p : prototypeChart.1,
        (∀ v, chart e v = p.1 → 10 + v ∈ S) → P502.chartEmbedding prototypeChart p ∈ region d' (1 / ((l : ℝ) + 1)) := by
      intro d d' S hd hS p hp
      obtain ⟨v, hv⟩ : ∃ v, chart e v = p.1 := ⟨_, chart_back e _⟩
      have h3 := RegionInto.zero hd (hS ⟨_, hp v hv, rfl⟩)
      rw [shell_chart, hv] at h3
      exact P571.region_mono d' (by positivity) h3
    have dd : ∀ v, dist (10 + v) (10 : ℂ) = ‖v‖ := fun v => by simp [dist_eq_norm]
  · refine into i0 h.start _ fun v hv => ?_
    have h1 : dist _ _ ≤ 9/10 * (actualShell e).radius := hT.1
    have h2 : (9/10 - 1/4) * (actualShell e).radius ≤ _ := (hT.2.2 0).1
    rw [← hv, chart_center] at h1 h2
    change _ ≤ dist (10 + v) (10 : ℂ) ∧ dist (10 + v) (10 : ℂ) ≤ _
    rw [dd]
    constructor <;> nlinarith
  · refine into i1 h.stop _ fun v hv => ?_
    have h1 : 21/10 * (actualShell e).radius ≤ _ := hT.2.1
    have h2 : _ ≤ (21/10 + 1/4) * (actualShell e).radius := (hT.2.2 1).2
    rw [← hv, chart_center] at h1 h2
    change _ ≤ dist (10 + v) (10 : ℂ) ∧ dist (10 + v) (10 : ℂ) ≤ _
    rw [dd]
    constructor <;> nlinarith
  · refine into i2 h.band _ fun v hv => ?_
    have h1 : (9/10 - 1/4) * (actualShell e).radius ≤ _ := (hT.2.2 t).1
    have h2 : _ ≤ (21/10 + 1/4) * (actualShell e).radius := (hT.2.2 t).2
    rw [← hv, chart_center] at h1 h2
    change _ ≤ dist (10 + v) (10 : ℂ) ∧ dist (10 + v) (10 : ℂ) ≤ _
    rw [dd]
    constructor <;> nlinarith

end CriticalFK.P1750
