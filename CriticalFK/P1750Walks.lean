import CriticalFK.P1750Lower
import CriticalFK.P1746Cutoffs
import CriticalFK.P373Measurable

/-! P1750, shortcuts (pp. 160-161): in one shell the shortcut event is a condition on the profiles of the tests around the
half-squares and on the internal metric of the buffer. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1750
open I01 S17 P546 P1743 P1746 P373

/-- Centre of the half-square, and the two ends, in shell coordinates. -/
abbrev Par := ℂ × (ringWindow × ringWindow)

/-- The half-square in shell coordinates. -/
abbrev half (d : ℝ) (e : Fin 4) (z : ℂ) : HalfRectangle := ⟨z, d, e⟩

def params (d : ℝ) (e : Fin 4) : Set Par :=
  {p | (4/3 ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ 5/3) ∧ p.2.1.1 ∈ (half d e p.1).face false ∧ p.2.2.1 ∈ (half d e p.1).face true}

/-- The two-port tests around the half-square and its two ends. -/
def around (d : ℝ) (e : Fin 4) (q : ℕ) : Set Par :=
  {p | ∃ c₀ c₁ c, (testCode q = ([c₀, c₁], c, []) ∧ testSupport q ⊆ trialBand) ∧ pt (10 + p.2.1.1) ∈ region c₀ 0 ∧
    pt (10 + p.2.2.1) ∈ region c₁ 0 ∧ ∀ v ∈ (half d e p.1).carrier, pt (10 + v) ∈ region c 0}

theorem half_norm {d : ℝ} (hd : 0 < d) {e : Fin 4} {z v : ℂ} (hv : v ∈ (half d e z).carrier) : ‖v - z‖ ≤ 2 * d := by
  obtain ⟨h1, h2, h3⟩ := mem_carrier.1 hv
  exact norm_le_two e _ (abs_le.2 ⟨by linarith, h2⟩) h3

theorem half_ring {d : ℝ} (hd : 0 < d) (hd1 : d < 1/100) {e : Fin 4} {z v : ℂ} (hz : 4/3 ≤ ‖z‖ ∧ ‖z‖ ≤ 5/3)
    (hv : v ∈ (half d e z).carrier) : 13/10 ≤ ‖v‖ ∧ ‖v‖ ≤ 17/10 := by
  have h := half_norm hd hv
  have h1 := norm_sub_norm_le z v
  have h2 := norm_sub_norm_le v z
  rw [norm_sub_rev z v] at h1
  constructor <;> linarith

theorem params_compact {d : ℝ} (hd : 0 < d) (hd1 : d < 1/100) (e : Fin 4) : IsCompact (params d e) := by
  let C : Set (ℂ × (ℂ × ℂ)) := {p | (4/3 ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ 5/3) ∧ p.2.1 ∈ (half d e p.1).face false ∧
    p.2.2 ∈ (half d e p.1).face true}
  have hf : ∀ (b : Bool) {f : ℂ × (ℂ × ℂ) → ℂ}, Continuous f → IsClosed {p | f p ∈ (half d e p.1).face b} := by
    intro b f hf
    have ha : Continuous fun p => al e (f p - p.1) := (continuous_al e).comp (hf.sub continuous_fst)
    have hb : Continuous fun p => |ac e (f p - p.1)| := ((continuous_ac e).comp (hf.sub continuous_fst)).abs
    exact ((isClosed_le continuous_const ha).inter ((isClosed_le ha continuous_const).inter
      (isClosed_le hb continuous_const))).inter (isClosed_eq ha (continuous_const (y := if b then d else 0)))
  have hC : IsClosed C := ((isClosed_le continuous_const continuous_fst.norm).inter
    (isClosed_le continuous_fst.norm continuous_const)).inter ((hf false continuous_snd.fst).inter (hf true continuous_snd.snd))
  have hin : ∀ p ∈ C, (13/10 ≤ ‖p.2.1‖ ∧ ‖p.2.1‖ ≤ 17/10) ∧ 13/10 ≤ ‖p.2.2‖ ∧ ‖p.2.2‖ ≤ 17/10 := fun p hp =>
    ⟨half_ring hd hd1 hp.1 hp.2.1.1, half_ring hd hd1 hp.1 hp.2.2.1⟩
  have hK : IsCompact C := (isCompact_closedBall (0 : ℂ × (ℂ × ℂ)) 5).of_isClosed_subset hC fun p hp => by
    have := hin p hp
    rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def]
    exact max_le (by linarith [hp.1.2]) (max_le (by linarith [this.1.2]) (by linarith [this.2.2]))
  have hi : Topology.IsInducing fun p : Par => (p.1, (p.2.1.1, p.2.2.1)) :=
    Topology.IsInducing.id.prodMap prod_val_inducing
  refine hi.isCompact_preimage' hK fun p hp => ?_
  have := hin p hp
  exact ⟨(p.1, ⟨p.2.1, by linarith [this.1.1], by linarith [this.1.2]⟩, ⟨p.2.2, by linarith [this.2.1], by linarith [this.2.2]⟩), rfl⟩

theorem around_open (d : ℝ) (e : Fin 4) (q : ℕ) : IsOpen (around d e q) := by
  have hpt : Continuous (pt : ℂ → ST1.Sphere) := OnePoint.continuous_coe
  have : around d e q = ⋃ c₀, ⋃ c₁, ⋃ c, ⋃ (_ : testCode q = ([c₀, c₁], c, []) ∧ testSupport q ⊆ trialBand),
      {p : Par | pt (10 + p.2.1.1) ∈ region c₀ 0} ∩ ({p : Par | pt (10 + p.2.2.1) ∈ region c₁ 0} ∩
        {p : Par | ∀ v ∈ (half d e p.1).carrier, pt (10 + v) ∈ region c 0}) := by
    ext p; simp only [around, mem_ofPred_eq, mem_iUnion, mem_inter_iff, exists_prop]
  rw [this]
  refine isOpen_iUnion fun c₀ => isOpen_iUnion fun c₁ => isOpen_iUnion fun c => isOpen_iUnion fun _ => .inter ?_ (.inter ?_ ?_)
  · exact (P571.region_open c₀ 0).preimage (hpt.comp (by fun_prop))
  · exact (P571.region_open c₁ 0).preimage (hpt.comp (by fun_prop))
  · have hs : {p : Par | ∀ v ∈ (half d e p.1).carrier, pt (10 + v) ∈ region c 0} =
        {p | ∀ k ∈ (half d e 0).carrier, pt (10 + (p.1 + k)) ∈ region c 0} := by
      ext p
      constructor
      · intro h k hk
        refine h _ ?_
        rw [mem_carrier] at hk ⊢
        simpa using hk
      · intro h v hv
        have := h (v - p.1) (by rw [mem_carrier] at hv ⊢; simpa using hv)
        simpa using this
    rw [hs, isOpen_iff_mem_nhds]
    intro p hp
    refine (isCompact_carrier _).eventually_forall_of_forall_eventually fun k hk => ?_
    exact ((P571.region_open c 0).preimage (hpt.comp (show Continuous fun a : Par × ℂ => 10 + (a.1.1 + a.2) by
      fun_prop))).mem_nhds (hp k hk)

/-! ### Scaling -/

theorem al_smul (e : Fin 4) (r : ℝ) (w : ℂ) : al e (r * w) = r * al e w := by
  unfold al; split_ifs <;> simp

theorem ac_smul (e : Fin 4) (r : ℝ) (w : ℂ) : ac e (r * w) = r * ac e w := by
  unfold ac; split_ifs <;> simp

theorem chart_carrier (c : S15.GridCode) {d : ℝ} {e : Fin 4} {z v : ℂ} :
    chart c v ∈ (half (d * (actualShell c).radius) e (chart c z)).carrier ↔ v ∈ (half d e z).carrier := by
  have hr := radius_pos c
  have h : chart c v - chart c z = (actualShell c).radius * (v - z) := by unfold chart; ring
  rw [mem_carrier, mem_carrier]
  change 0 ≤ al e (chart c v - chart c z) ∧ al e (chart c v - chart c z) ≤ d * _ ∧ |ac e (chart c v - chart c z)| ≤ d * _ ↔
    0 ≤ al e (v - z) ∧ al e (v - z) ≤ d ∧ |ac e (v - z)| ≤ d
  rw [h, al_smul, ac_smul, abs_mul, abs_of_pos hr, mul_comm d, mul_le_mul_iff_right₀ hr, mul_le_mul_iff_right₀ hr,
    mul_nonneg_iff_of_pos_left hr]

theorem chart_face (c : S15.GridCode) {d : ℝ} {e : Fin 4} {z v : ℂ} {b : Bool} :
    chart c v ∈ (half (d * (actualShell c).radius) e (chart c z)).face b ↔ v ∈ (half d e z).face b := by
  have hr := radius_pos c
  have h : chart c v - chart c z = (actualShell c).radius * (v - z) := by unfold chart; ring
  rw [mem_face, mem_face, chart_carrier]
  refine and_congr_right fun _ => ?_
  change al e (chart c v - chart c z) = (if b then d * _ else 0) ↔ al e (v - z) = if b then d else 0
  rw [h, al_smul]
  cases b
  · simp [hr.ne']
  · simp only [ite_true]
    rw [mul_comm d]
    exact mul_right_inj' hr.ne'

theorem permitted (c : S15.GridCode) {d δ : ℝ} (hd : 0 < d) (hδ : 0 < δ) (hdδ : d + δ < 1/100) {e : Fin 4} {z : ℂ}
    (hz : 4/3 ≤ ‖z‖ ∧ ‖z‖ ≤ 5/3) (hzO : chart c z ∈ (prototypeChart.1 : Set ℂ))
    (hO : (placed c ringWindow : Set ℂ) ⊆ prototypeChart.1) :
    PermittedRectangle (O := prototypeChart.1) (middle shellGeometry (actualShell c)) (buffer shellGeometry (actualShell c))
      (d * (actualShell c).radius) (δ * (actualShell c).radius) (half (d * (actualShell c).radius) e (chart c z)) := by
  have hr := radius_pos c
  refine ⟨rfl, by positivity, by positivity, ⟨⟨chart c z, hzO⟩, ?_, rfl⟩, ?_⟩
  · change (2 * 1 + 2) / 3 * _ ≤ dist (chart c z) _ ∧ dist (chart c z) _ ≤ (1 + 2 * 2) / 3 * _
    rw [chart_center]
    constructor <;> nlinarith
  · intro p hp y hy
    obtain ⟨v, rfl⟩ : ∃ v, chart c v = p := ⟨_, chart_back c p⟩
    obtain ⟨w, rfl⟩ : ∃ w, chart c w = y := ⟨_, chart_back c y⟩
    have h1 := half_ring hd (by linarith) hz ((chart_carrier c).1 hp)
    rw [Metric.mem_closedBall, chart_dist] at hy
    have h2 : dist w v ≤ δ := le_of_mul_le_mul_left (by linarith) hr
    rw [dist_eq_norm] at h2
    have h3 := norm_sub_norm_le v w
    have h4 := norm_sub_norm_le w v
    rw [norm_sub_rev v w] at h3
    have h5 : w ∈ (ringWindow : Set ℂ) := ⟨by linarith, by linarith⟩
    refine ⟨⟨chart c w, hO (mem_placed.2 h5)⟩, ?_, rfl⟩
    change (1 - 1/4) * _ < dist (chart c w) _ ∧ dist (chart c w) _ < 4 * _
    rw [chart_center]
    constructor <;> nlinarith [h5.1, h5.2]

/-! ### Frames: how the tests around the shell are read -/

/-- The tests q' which are read for the test q, at the shell c. -/
structure Frame (c : S15.GridCode) (Rel : ℕ → ℕ → Prop) : Prop where
  into : ∀ {q q' c₀ c₁ c₂}, Rel q q' → testCode q = ([c₀, c₁], c₂, []) → ∃ c₀' c₁' c₂',
    testCode q' = ([c₀', c₁'], c₂', []) ∧ (∀ w, pt (10 + w) ∈ region c₀ 0 → pt (chart c w) ∈ region c₀' 0) ∧
    (∀ w, pt (10 + w) ∈ region c₁ 0 → pt (chart c w) ∈ region c₁' 0) ∧
    ∀ w, pt (10 + w) ∈ region c₂ 0 → pt (chart c w) ∈ region c₂' 0
  onto : ∀ {q' c₀' c₁' c₂'}, testCode q' = ([c₀', c₁'], c₂', []) →
    (∀ z ∈ testSupport q', 3/5 * (actualShell c).radius ≤ dist z (actualShell c).center ∧
      dist z (actualShell c).center ≤ 9/2 * (actualShell c).radius) → ∀ {a b : ℂ} {K : Set ℂ}, IsCompact K →
    (∀ v ∈ K, 3/5 < ‖v‖ ∧ ‖v‖ < 9/2) →
    pt (chart c a) ∈ region c₀' 0 → pt (chart c b) ∈ region c₁' 0 → (∀ v ∈ K, pt (chart c v) ∈ region c₂' 0) →
    ∃ q c₀ c₁ c₂, Rel q q' ∧ (testCode q = ([c₀, c₁], c₂, []) ∧ testSupport q ⊆ trialBand) ∧ pt (10 + a) ∈ region c₀ 0 ∧
      pt (10 + b) ∈ region c₁ 0 ∧ ∀ v ∈ K, pt (10 + v) ∈ region c₂ 0

variable {Ω : Type} [MeasurableSpace Ω]

/-- A certificate bounds the profile of every test around it. -/
theorem prof_le {x : OrdinaryData Ω} {ξ : ℝ} {i : ℤ} {ω : Ω} {K : Set prototypeChart.1} {a b : prototypeChart.1} {t : ℝ≥0}
    (hE : OrderedWalkLaws (x.passage ξ i)) (h : EndRealized (x.passage ξ i) ω K a b t) {q : ℕ} {c₀ c₁ c₂ : RegionCode}
    (hq : testCode q = ([c₀, c₁], c₂, [])) (h0 : pt a.1 ∈ region c₀ 0) (h1 : pt b.1 ∈ region c₁ 0)
    (h2 : ∀ z ∈ K, pt z.1 ∈ region c₂ 0) : prof x ξ i ω q ≤ t := by
  have hc := (P502.chartEmbedding_open prototypeChart).continuous
  refine iSup_le fun k => ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
  have hk : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
  have near : ∀ {d : RegionCode} {p : prototypeChart.1}, pt p.1 ∈ region d 0 → ∃ ε : ℝ, 0 < ε ∧ ∀ y, dist y p < ε →
      P502.chartEmbedding prototypeChart y ∈ region d (1 / ((k : ℝ) + 1)) := by
    intro d p hp
    exact Metric.isOpen_iff.1 ((P571.region_open d (1 / ((k : ℝ) + 1))).preimage hc) p (P571.region_mono d hk hp)
  obtain ⟨ε₀, he0, hn0⟩ := near h0
  obtain ⟨ε₁, he1, hn1⟩ := near h1
  have hpos : (0 : ℝ) < min ε₀ ε₁ := lt_min he0 he1
  have hw := h (P502.chartEmbedding prototypeChart ⁻¹' region c₂ (1 / ((k : ℝ) + 1)))
    ((P571.region_open c₂ _).preimage hc) (fun z hz => P571.region_mono c₂ hk (h2 z hz)) ⟨_, hpos.le⟩ η hpos hη
  refine liminf_le_of_frequently_le' (hw.mono fun j hj => ?_).frequently
  obtain ⟨w, hw, d0, d1, -, p01, -⟩ := hj
  obtain ⟨v0, v1, L, -⟩ := hE.1 ω j w hw
  obtain ⟨g1, g2, g3, g4, -⟩ := L 0 _ (Nat.zero_le _) le_rfl
  refine (val_le hq g1 ?_ ?_ fun s => p01.2.1 ⟨s, rfl⟩).trans p01.2.2
  · rw [g3]; exact hn0 _ (d0.trans_le (min_le_left _ _))
  · rw [g4]; exact hn1 _ (d1.trans_le (min_le_right _ _))

omit [MeasurableSpace Ω] in
theorem endWalk_of {E : PassageData Ω prototypeChart.1 fun _ => WalkCode} (hE : E.WalkLaws) {ω : Ω} {j : ℕ} {v : WalkCode}
    {V : Set prototypeChart.1} {x y : prototypeChart.1} {t ε η : ℝ≥0} (hv : E.available ω j v)
    (d0 : dist (E.draw ω j v 0) x < ε) (d1 : dist (E.draw ω j v 1) y < ε) (hr : range (E.draw ω j v) ⊆ V)
    (hc : E.cost ω j v ≤ (t : ℝ≥0∞) + η) : EndWalk E ω j V x y t ε η v := by
  obtain ⟨v0, v1, L, -⟩ := hE ω j v hv
  obtain ⟨a1, a2, -, -, a5⟩ := L 0 0 le_rfl (Nat.zero_le _)
  obtain ⟨b1, b2, -, -, b5⟩ := L 0 _ (Nat.zero_le _) le_rfl
  obtain ⟨c1, c2, -, -, c5⟩ := L _ _ le_rfl le_rfl
  refine ⟨hv, v0 ▸ d0, v1 ▸ d1, ⟨a1, a5.trans hr, ?_⟩, ⟨b1, b5.trans hr, ?_⟩, ⟨c1, c5.trans hr, ?_⟩⟩
  · simp [PassageData.cost, a2]
  · rw [PassageData.cost, b2]; exact hc
  · simp [PassageData.cost, c2]

/-- Small profiles of the tests around a compact give a certificate. -/
theorem realized_of {x : OrdinaryData Ω} {ξ : ℝ} {i : ℤ} {ω : Ω} {K V₀ : Set prototypeChart.1} {a b : prototypeChart.1}
    {t : ℝ≥0} (hE : OrderedWalkLaws (x.passage ξ i)) (hpu : (x.passage ξ i).PositiveUnits)
    (hmesh : LocalEdgeMesh (x.passage ξ i) ω) (hlim : Limits x ξ i ω) (hK : IsCompact K) (hV₀ : IsOpen V₀) (hKV₀ : K ⊆ V₀)
    (h : ∀ q c₀ c₁ c₂, testCode q = ([c₀, c₁], c₂, []) → pt a.1 ∈ region c₀ 0 → pt b.1 ∈ region c₁ 0 →
      (∀ z ∈ K, pt z.1 ∈ region c₂ 0) → testSupport q ⊆ closure (Subtype.val '' V₀) → prof x ξ i ω q ≤ t) :
    EndRealized (x.passage ξ i) ω K a b t := by
  intro V hV hKV ε η hε hη
  have hc : IsOpenEmbedding (P502.chartEmbedding prototypeChart) := P502.chartEmbedding_open prototypeChart
  have hε3 : (0 : ℝ) < ε / 3 := by have : (0 : ℝ) < ε := hε; positivity
  obtain ⟨A, hA, haA, hAs⟩ := P546.exists_between_compact (isCompact_singleton (x := a))
    (Metric.isOpen_ball (x := a) (ε := (ε : ℝ) / 3)) (singleton_subset_iff.2 (Metric.mem_ball_self hε3))
  obtain ⟨B, hB, hbB, hBs⟩ := P546.exists_between_compact (isCompact_singleton (x := b))
    (Metric.isOpen_ball (x := b) (ε := (ε : ℝ) / 3)) (singleton_subset_iff.2 (Metric.mem_ball_self hε3))
  obtain ⟨c₀, k₀, h0, h0'⟩ := P571.exists_code (isCompact_singleton (x := P502.chartEmbedding prototypeChart a))
    (hc.isOpenMap _ isOpen_interior) (singleton_subset_iff.2 (mem_image_of_mem _ (haA rfl)))
  obtain ⟨c₁, k₁, h1, h1'⟩ := P571.exists_code (isCompact_singleton (x := P502.chartEmbedding prototypeChart b))
    (hc.isOpenMap _ isOpen_interior) (singleton_subset_iff.2 (mem_image_of_mem _ (hbB rfl)))
  obtain ⟨c₂, k₂, h2, h2'⟩ := P571.exists_code (hK.image hc.continuous) (hc.isOpenMap _ (hV.inter hV₀))
    (image_mono (subset_inter hKV hKV₀))
  let k := max k₀ (max k₁ k₂)
  have h0'' := h0' k (le_max_left _ _)
  have h1'' := h1' k ((le_max_left _ _).trans (le_max_right _ _))
  have h2'' := h2' k ((le_max_right _ _).trans (le_max_right _ _))
  have hcode := P571.portTest_code c₀ c₁ c₂
  have hsup : testSupport (P571.portTest c₀ c₁ c₂) ⊆ closure (Subtype.val '' V₀) := by
    refine (iInter_subset _ k).trans (closure_mono fun w hw => ?_)
    have h3 : pt w ∈ region c₂ (1 / ((k : ℝ) + 1)) := by
      have : pt w ∈ (tests (P571.portTest c₀ c₁ c₂) k).confinement := hw
      rwa [tests, hcode] at this
    obtain ⟨z, hz, hzw⟩ := h2'' h3
    exact ⟨z, hz.2, OnePoint.coe_injective hzw⟩
  have hle := (lim_le_prof x ξ i ω _ k).trans (h _ c₀ c₁ c₂ hcode (h0 rfl) (h1 rfl)
    (fun z hz => h2 (mem_image_of_mem _ hz)) hsup)
  have hlt : liminf (fun j => val x ξ i ω j (P571.portTest c₀ c₁ c₂) k) atTop < t + η :=
    hle.trans_lt (ENNReal.lt_add_right ENNReal.coe_ne_top (by exact_mod_cast hη.ne'))
  filter_upwards [(hlim _ k).eventually (gt_mem_nhds hlt), walk_of_val hcode hE hpu hmesh hA hB
    (h0''.trans (image_mono interior_subset)) (h1''.trans (image_mono interior_subset))
    (h2''.trans (image_mono inter_subset_left)) hε3] with j hj hw
  obtain ⟨w, g1, ⟨a', ha', d0⟩, ⟨b', hb', d1⟩, g4, g5⟩ := hw _ hj
  refine ⟨w, endWalk_of hE.1 g1 ?_ ?_ g4 g5.le⟩
  · have := Metric.mem_ball.1 (hAs ha')
    have := dist_triangle ((x.passage ξ i).draw ω j w 0) a' a
    linarith
  · have := Metric.mem_ball.1 (hBs hb')
    have := dist_triangle ((x.passage ξ i).draw ω j w 1) b' b
    linarith

/-- The condition on metric and profiles. -/
def Short (d : ℝ) (c₁ : ℝ≥0) (m : P02.Distance ringWindow) (P : ℕ → ℝ≥0∞) : Prop :=
  ∃ e, ∃ p ∈ params d e, ∀ q, p ∈ around d e q → P q ≤ c₁ * m p.2

theorem shortcut_iff {x : OrdinaryData Ω} {ξ : ℝ} {i : ℤ} {ω : Ω} (hE : OrderedWalkLaws (x.passage ξ i))
    (hpu : (x.passage ξ i).PositiveUnits) (hmesh : LocalEdgeMesh (x.passage ξ i) ω) (hlim : Limits x ξ i ω)
    {c : S15.GridCode} {Rel : ℕ → ℕ → Prop} (hF : Frame c Rel) (hO : (placed c ringWindow : Set ℂ) ⊆ prototypeChart.1)
    {D : P02.Distance prototypeChart.1} {m : P02.Distance ringWindow} {u : ℝ≥0∞} (hu : u ≠ ∞)
    (hD : ∀ v w : ringWindow, P02.internalDistance D {z | z.1 ∈ (placed c ringWindow : Set ℂ)}
      ⟨chart c v, hO (mem_placed.2 v.2)⟩ ⟨chart c w, hO (mem_placed.2 w.2)⟩ = u * m (v, w)) (hm : ∀ p, m p ≠ ∞)
    {P : ℕ → ℝ≥0∞} (hP : ∀ q, testSupport q ⊆ trialBand → ∀ t, P q ≤ t ↔ ∀ q', Rel q q' → prof x ξ i ω q' ≤ u * t)
    {d δ : ℝ} (hd : 0 < d) (hδ : 0 < δ) (hdδ : d + δ < 1/100) (c₁ : ℝ≥0) :
    RectangleShortcut (x.passage ξ i) ω D (middle shellGeometry (actualShell c)) (buffer shellGeometry (actualShell c))
      (d * (actualShell c).radius) (δ * (actualShell c).radius) c₁ ↔ Short d c₁ m P := by
  have hr := radius_pos c
  have hbuf : (buffer shellGeometry (actualShell c) : Set prototypeChart.1) = {z | z.1 ∈ (placed c ringWindow : Set ℂ)} := by
    ext ⟨z, hz⟩
    obtain ⟨w, rfl⟩ : ∃ w, chart c w = z := ⟨_, chart_back c z⟩
    change (1 - 1/4) * _ < dist (chart c w) _ ∧ dist (chart c w) _ < 4 * _ ↔ chart c w ∈ (placed c ringWindow : Set ℂ)
    rw [mem_placed, chart_center]
    change _ ↔ 3/4 < ‖w‖ ∧ ‖w‖ < 4
    constructor
    · rintro ⟨h1, h2⟩; constructor <;> nlinarith
    · rintro ⟨h1, h2⟩; constructor <;> nlinarith
  have hd1 : d < 1/100 := by linarith
  have comm : ∀ v : ringWindow × ringWindow, u * (c₁ * m v) = c₁ * (u * m v) := fun v => by ring
  constructor
  · rintro ⟨⟨z', d', e⟩, ⟨a, haO⟩, ⟨b, hbO⟩, t, ⟨hw, -, -, ⟨z₀, hz₀, hz₀'⟩, hroom⟩, ha, hb, hcert, hle⟩
    obtain rfl : d' = d * (actualShell c).radius := hw
    obtain ⟨z, rfl⟩ : ∃ z, chart c z = z' := ⟨_, chart_back c z'⟩
    obtain ⟨v, rfl⟩ : ∃ v, chart c v = a := ⟨_, chart_back c a⟩
    obtain ⟨w, rfl⟩ : ∃ w, chart c w = b := ⟨_, chart_back c b⟩
    have hz : 4/3 ≤ ‖z‖ ∧ ‖z‖ ≤ 5/3 := by
      have h1 : (2 * 1 + 2) / 3 * (actualShell c).radius ≤ dist z₀.1 (actualShell c).center ∧
        dist z₀.1 (actualShell c).center ≤ (1 + 2 * 2) / 3 * (actualShell c).radius := hz₀
      have h2 : z₀.1 = chart c z := hz₀'
      rw [h2, chart_center] at h1
      constructor <;> nlinarith [h1.1, h1.2]
    have hv := (chart_face c (d := d)).1 ha
    have hw := (chart_face c (d := d)).1 hb
    have rv := half_ring hd hd1 hz hv.1
    have rw' := half_ring hd hd1 hz hw.1
    let v' : ringWindow := ⟨v, by linarith [rv.1], by linarith [rv.2]⟩
    let w' : ringWindow := ⟨w, by linarith [rw'.1], by linarith [rw'.2]⟩
    refine ⟨e, (z, v', w'), ⟨hz, hv, hw⟩, fun q hq => ?_⟩
    obtain ⟨k₀, k₁, k₂, ⟨hcode, hsup⟩, q0, q1, q2⟩ := hq
    refine (hP q hsup _).2 fun q' hq' => ?_
    obtain ⟨k₀', k₁', k₂', hcode', i0, i1, i2⟩ := hF.into hq' hcode
    have hreal := ((certificate_iff _ ω _ _ _ t).1 hcert).2.2.2
    refine (prof_le hE hreal hcode' (i0 _ q0) (i1 _ q1) fun y hy => ?_).trans ?_
    · obtain ⟨y', hy'⟩ : ∃ y', chart c y' = y.1 := ⟨_, chart_back c y.1⟩
      rw [← hy']
      refine i2 _ (q2 _ ((chart_carrier c (d := d)).1 ?_))
      rw [hy']; exact hy
    · rw [comm, ← hD v' w', ← hbuf]; exact hle
  · rintro ⟨e, ⟨z, v, w⟩, ⟨hz, hv, hw⟩, h⟩
    have hzO : chart c z ∈ (prototypeChart.1 : Set ℂ) := hO (mem_placed.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩)
    have hfin : (c₁ : ℝ≥0∞) * (u * m (v, w)) ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top hu (hm _))
    refine ⟨half (d * (actualShell c).radius) e (chart c z), ⟨chart c v, hO (mem_placed.2 v.2)⟩, ⟨chart c w, hO (mem_placed.2 w.2)⟩,
      (c₁ * (u * m (v, w))).toNNReal, permitted c hd hδ hdδ hz hzO hO, (chart_face c).2 hv, (chart_face c).2 hw, ?_, ?_⟩
    · have hsub : (half (d * (actualShell c).radius) e (chart c z)).carrier ⊆ (placed c ringWindow : Set ℂ) := by
        intro y hy
        obtain ⟨y', rfl⟩ : ∃ y', chart c y' = y := ⟨_, chart_back c y⟩
        have := half_ring hd hd1 hz ((chart_carrier c).1 hy)
        exact mem_placed.2 ⟨by linarith [this.1], by linarith [this.2]⟩
      have hKc : IsCompact (Subtype.val ⁻¹' (half (d * (actualShell c).radius) e (chart c z)).carrier : Set prototypeChart.1) :=
        Topology.IsInducing.subtypeVal.isCompact_preimage' (isCompact_carrier _) fun y hy => ⟨⟨y, hO (hsub hy)⟩, rfl⟩
      refine (certificate_iff _ ω _ _ _ _).2 ⟨hKc, ((chart_face c).2 hv).1, ((chart_face c).2 hw).1, ?_⟩
      refine realized_of hE hpu hmesh hlim hKc (V₀ := {z | z.1 ∈ (placed c ringWindow : Set ℂ)})
        ((placed c ringWindow).isOpen.preimage continuous_subtype_val) (fun y hy => hsub hy) ?_
      intro q' k₀' k₁' k₂' hcode' q0 q1 q2 hsup
      rw [ENNReal.coe_toNNReal hfin]
      obtain ⟨q, k₀, k₁, k₂, hrel, hq, a0, a1, a2⟩ := hF.onto hcode' (fun y hy => by
        have hcl : IsClosed {y : ℂ | 3/5 * (actualShell c).radius ≤ dist y (actualShell c).center ∧
            dist y (actualShell c).center ≤ 9/2 * (actualShell c).radius} :=
          (isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
            (isClosed_le (continuous_id.dist continuous_const) continuous_const)
        refine closure_minimal ?_ hcl (hsup hy)
        rintro _ ⟨y, hy, rfl⟩
        obtain ⟨y', hy'⟩ : ∃ y', chart c y' = y.1 := ⟨_, chart_back c y.1⟩
        have hy2 : chart c y' ∈ (placed c ringWindow : Set ℂ) := hy' ▸ hy
        have h1 : 3/4 < ‖y'‖ ∧ ‖y'‖ < 4 := mem_placed.1 hy2
        change _ ≤ dist y.1 _ ∧ dist y.1 _ ≤ _
        rw [← hy', chart_center]
        constructor <;> nlinarith [h1.1, h1.2]) (isCompact_carrier (half d e z))
        (fun y hy => by have := half_ring hd hd1 hz hy; exact ⟨by linarith [this.1], by linarith [this.2]⟩) q0 q1
        (fun y hy => q2 ⟨chart c y, hO (hsub ((chart_carrier c).2 hy))⟩ ((chart_carrier c).2 hy))
      rw [← comm]
      exact (hP q hq.2 _).1 (h q ⟨k₀, k₁, k₂, hq, a0, a1, a2⟩) q' hrel
    · rw [ENNReal.coe_toNNReal hfin, hbuf, hD v w]

end CriticalFK.P1750
