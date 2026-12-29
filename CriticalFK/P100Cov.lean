import CriticalFK.P100Scale
import CriticalFK.P112Parent
import CriticalFK.P88Aut

/-! Two disks which differ by an automorphism, with a branch and its scaled branch: complement,
target component, birth time and born region correspond. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal NNReal
namespace CriticalFK.P100
open CriticalFK.S05
open S04 (DiskAut autMap)

/-- `A` carries the disk `d'` to `d`; the parent charts differ by the factor `√c`. -/
structure Cov (γ : ℝ) (A : DiskAut) (c : ℝ≥0) (d d' : MarkedD) : Prop where
  marks : P112.Marks d
  marks' : P112.Marks d'
  chart : ∀ w : ℂ, 0 ≤ w.im → autMap A (P110.Mo d'.1.2 (P101.mid d'.1.2 d'.2) w) =
    P110.Mo d.1.2 (P101.mid d.1.2 d.2) ((Real.sqrt c : ℂ) * w)
  tgt : autMap A d'.2 = d.2
  field : unitField γ d'.1.1 = chg γ dWin (autMap A) (unitField γ d.1.1)

/-- a tame branch started at zero -/
def Fair (g : Geometry) : Prop := P103.Tame g ∧ g.full 0 = 0

/-! ## The automorphism on sets -/

theorem aut_ball (A : DiskAut) {z : ℂ} (hz : z ∈ IGBlueprint.D) : autMap A z ∈ IGBlueprint.D :=
  mem_ball_zero_iff.2 (P88.autMap_lt A (mem_ball_zero_iff.1 hz))

theorem mem_D {z : ℂ} : z ∈ IGBlueprint.D ↔ ‖z‖ < 1 := mem_ball_zero_iff

theorem aut_left (A : DiskAut) {z : ℂ} (hz : ‖z‖ ≤ 1) : autMap (P88.autI A) (autMap A z) = z := P88.autI_autMap A hz
theorem aut_right (A : DiskAut) {z : ℂ} (hz : ‖z‖ ≤ 1) : autMap A (autMap (P88.autI A) z) = z := P88.autMap_autI A hz

theorem aut_le (A : DiskAut) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖autMap A z‖ ≤ 1 := by
  rcases hz.lt_or_eq with h | h
  exacts [(P88.autMap_lt A h).le, (P88.autMap_circle A h).le]

theorem aut_inj (A : DiskAut) {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (h : autMap A z = autMap A w) : z = w := by
  rw [← aut_left A hz, h, aut_left A hw]

theorem aut_cont (A : DiskAut) : ContinuousOn (autMap A) (Metric.closedBall 0 1) := fun z hz => by
  unfold S04.autMap
  exact ((continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).div
    (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
    (P88.one_sub_ne A.2.1 (mem_closedBall_zero_iff.1 hz))).continuousWithinAt

theorem mem_aut {A : DiskAut} {S : Set ℂ} (hS : S ⊆ IGBlueprint.D) {z : ℂ} (hz : z ∈ IGBlueprint.D) :
    autMap A z ∈ autMap A '' S ↔ z ∈ S :=
  ⟨fun ⟨w, hw, e⟩ => aut_inj A (mem_D.1 (hS hw)).le (mem_D.1 hz).le e ▸ hw, fun h => mem_image_of_mem _ h⟩

theorem aut_image_D (A : DiskAut) : autMap A '' IGBlueprint.D = IGBlueprint.D := by
  refine Subset.antisymm (image_subset_iff.2 fun z hz => aut_ball A hz) fun z hz => ?_
  exact ⟨_, aut_ball (P88.autI A) hz, aut_right A (mem_D.1 hz).le⟩

/-- Components correspond. -/
theorem aut_comp (A : DiskAut) {S : Set ℂ} (hS : S ⊆ IGBlueprint.D) {q : ℂ} (hq : q ∈ IGBlueprint.D) :
    autMap A '' connectedComponentIn S q = connectedComponentIn (autMap A '' S) (autMap A q) := by
  have key : ∀ (B : DiskAut) {R : Set ℂ}, R ⊆ IGBlueprint.D → ∀ {p : ℂ}, p ∈ IGBlueprint.D →
      autMap B '' connectedComponentIn R p ⊆ connectedComponentIn (autMap B '' R) (autMap B p) := by
    intro B R hR p hp
    by_cases h : p ∈ R
    · refine IsPreconnected.subset_connectedComponentIn (isPreconnected_connectedComponentIn.image _
        ((aut_cont B).mono fun z hz => ?_)) (mem_image_of_mem _ (mem_connectedComponentIn h))
        (image_mono (connectedComponentIn_subset _ _))
      exact Metric.ball_subset_closedBall (hR (connectedComponentIn_subset _ _ hz))
    · rw [connectedComponentIn_eq_empty h, image_empty]; exact empty_subset _
  refine Subset.antisymm (key A hS hq) ?_
  have hS' : autMap A '' S ⊆ IGBlueprint.D := image_subset_iff.2 fun z hz => aut_ball A (hS hz)
  have h := key (P88.autI A) hS' (aut_ball A hq)
  have e : autMap (P88.autI A) '' (autMap A '' S) = S := by
    rw [image_image]
    exact (image_congr fun z hz => aut_left A (mem_D.1 (hS hz)).le).trans (image_id _)
  rw [e, aut_left A (mem_D.1 hq).le] at h
  intro z hz
  have hzD : z ∈ IGBlueprint.D := hS' (connectedComponentIn_subset _ _ hz)
  exact ⟨_, h (mem_image_of_mem _ hz), aut_right A (mem_D.1 hzD).le⟩

variable {γ : ℝ} {A : DiskAut} {c : ℝ≥0} {d d' : MarkedD} {g g' : Geometry}

/-! ## The branch -/

theorem Scaled.fair (s : Scaled c g g') (h : Fair g) : Fair g' := by
  refine ⟨⟨?_, fun t => ?_⟩, by rw [s.full, mul_zero, h.2, zero_div]⟩
  · rw [show g'.full = fun t => g.full (c * t) / (Real.sqrt c : ℂ) from funext s.full]
    exact (h.1.1.comp (continuous_const.mul continuous_id)).div_const _
  · rw [s.full, Complex.div_ofReal_im]
    exact div_nonneg (h.1.2 _) (Real.sqrt_nonneg _)

theorem Cov.trace (k : Cov γ A c d d') (s : Scaled c g g') (h : Fair g) (t : ℝ≥0) :
    autMap A (parentTrace d' g' t) = parentTrace d g (c * t) := by
  have h' := s.fair h
  have ha : (Real.sqrt c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (sqrt_pos' s.pos).ne'
  rw [P112.trace_eq k.marks' h'.1, P112.trace_eq k.marks h.1, k.chart _ (h'.1.2 t), s.full, mul_div_cancel₀ _ ha]

theorem trace_le (h : Fair g) (hd : P112.Marks d) (t : ℝ≥0) : ‖parentTrace d g t‖ ≤ 1 := by
  rw [P112.trace_eq hd h.1]
  have hm := P101.mid_im hd.1 hd.2.1 hd.2.2
  rcases (h.1.2 t).eq_or_lt with e | e
  · exact (P110.mo_real hd.1 (P101.mid_norm _ _) hm e.symm).le
  · exact (P110.mo_lt hd.1 (P101.mid_norm _ _) hm e).le

theorem Cov.compl (k : Cov γ A c d d') (s : Scaled c g g') (h : Fair g) (t : ℝ≥0) :
    autMap A '' complementAt d' g' t = complementAt d g (c * t) := by
  have h' := s.fair h
  ext z
  constructor
  · rintro ⟨w, ⟨hw, hn⟩, rfl⟩
    refine ⟨aut_ball A hw, ?_⟩
    rintro ⟨u, hu, e⟩
    refine hn ⟨c⁻¹ * u, ⟨zero_le, (inv_mul_le_iff₀ s.pos).2 hu.2⟩, ?_⟩
    refine aut_inj A (trace_le h' k.marks' _) (mem_D.1 hw).le ?_
    rw [k.trace s h, mul_inv_cancel_left₀ s.pos.ne', e]
  · rintro ⟨hz, hn⟩
    refine ⟨autMap (P88.autI A) z, ⟨aut_ball _ hz, ?_⟩, aut_right A (mem_D.1 hz).le⟩
    rintro ⟨u, hu, e⟩
    refine hn ⟨c * u, ⟨zero_le, mul_le_mul_right hu.2 c⟩, ?_⟩
    rw [← k.trace s h, e, aut_right A (mem_D.1 hz).le]

/-- A target component is one with a cap at the target. -/
theorem target_cap (hd : P112.Marks d) (h : Fair g) (t : ℝ≥0) :
    ∃ ε > 0, Metric.ball d.2 ε ∩ IGBlueprint.D ⊆ targetComponent d g t := by
  have hK : IsCompact (parentTrace d g '' Icc 0 t) := isCompact_Icc.image (P103.parentTrace_continuous d h.1)
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl d.2 (by
    rintro ⟨u, -, hu⟩; exact P112.trace_ne hd h.1 u hu)
  obtain ⟨⟨z, hz, hU⟩, δ, hδ, h1⟩ := P112.target_spec hd h.1 t
  refine ⟨ε, hε, ?_⟩
  have hsub : Metric.ball d.2 ε ∩ IGBlueprint.D ⊆ complementAt d g t := fun w hw => ⟨hw.2, hb hw.1⟩
  have hd2 : ‖d.2‖ = 1 := hd.2.1
  obtain ⟨r, hr1, hr2⟩ := exists_between (show max (max 0 (1 - δ)) (1 - ε) < 1 from
    max_lt (max_lt one_pos (by linarith)) (by linarith))
  have hr0 : 0 ≤ r := (le_max_left 0 (1 - δ)).trans ((le_max_left _ _).trans hr1.le)
  have hrU := h1 r ⟨(le_max_left _ _).trans_lt hr1, hr2⟩
  have hrB : (r : ℂ) * d.2 ∈ Metric.ball d.2 ε ∩ IGBlueprint.D := by
    constructor
    · rw [Metric.mem_ball, dist_eq_norm, show (r : ℂ) * d.2 - d.2 = ((r - 1 : ℝ) : ℂ) * d.2 by push_cast; ring,
        norm_mul, hd2, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      linarith [(le_max_right (max 0 (1 - δ)) (1 - ε)).trans_lt hr1]
    · rw [mem_D, norm_mul, hd2, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr2
  rw [hU] at hrU ⊢
  rw [connectedComponentIn_eq hrU]
  exact IsPreconnected.subset_connectedComponentIn ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected hrB hsub

theorem Cov.target (k : Cov γ A c d d') (s : Scaled c g g') (h : Fair g) (t : ℝ≥0) :
    autMap A '' targetComponent d' g' t = targetComponent d g (c * t) := by
  have h' := s.fair h
  refine P103.target_unique ?_ (P112.target_spec k.marks h.1 _)
  obtain ⟨⟨z, hz, hU⟩, -⟩ := P112.target_spec k.marks' h'.1 t
  obtain ⟨ε, hε, hb⟩ := target_cap k.marks' h' t
  constructor
  · refine ⟨autMap A z, by rw [← k.compl s h]; exact mem_image_of_mem _ hz, ?_⟩
    rw [← k.compl s h, hU]; exact aut_comp A diff_subset hz.1
  · have hd2 : ‖d.2‖ = 1 := k.marks.2.1
    have hc : ContinuousAt (autMap (P88.autI A)) d.2 := by
      unfold S04.autMap
      exact (continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).div
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) (P88.one_sub_ne (P88.autI A).2.1 hd2.le)
    have e : autMap (P88.autI A) d.2 = d'.2 := by rw [← k.tgt, aut_left A (show ‖d'.2‖ ≤ 1 from (show ‖d'.2‖ = 1 from k.marks'.2.1).le)]
    obtain ⟨δ, hδ, hs⟩ := Metric.continuousAt_iff.1 hc ε hε
    refine ⟨δ, hδ, fun r hr => ?_⟩
    have hr0 : 0 ≤ r := (le_max_left 0 (1 - δ)).trans hr.1.le
    have hrn : ‖(r : ℂ) * d.2‖ < 1 := by
      rw [norm_mul, hd2, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr.2
    refine ⟨autMap (P88.autI A) ((r : ℂ) * d.2), hb ⟨?_, aut_ball _ (mem_D.2 hrn)⟩, aut_right A hrn.le⟩
    rw [Metric.mem_ball, ← e]
    refine hs ?_
    rw [dist_eq_norm, show (r : ℂ) * d.2 - d.2 = ((r - 1 : ℝ) : ℂ) * d.2 by push_cast; ring,
        norm_mul, hd2, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith [hr.2])]
    linarith [(le_max_right 0 (1 - δ)).trans_lt hr.1]

theorem target_sub (d : MarkedD) (g : Geometry) (hd : P112.Marks d) (h : Fair g) (t : ℝ≥0) :
    targetComponent d g t ⊆ IGBlueprint.D := by
  obtain ⟨⟨z, hz, hU⟩, -⟩ := P112.target_spec hd h.1 t
  rw [hU]; exact (connectedComponentIn_subset _ _).trans diff_subset

theorem Cov.birth (k : Cov γ A c d d') (s : Scaled c g g') (h : Fair g) {q : ℂ} (hq : q ∈ IGBlueprint.D) :
    birthTime d g (autMap A q) = c * birthTime d' g' q := by
  have h' := s.fair h
  have key : ∀ t, autMap A q ∈ targetComponent d g (c * t) ↔ q ∈ targetComponent d' g' t := fun t => by
    rw [← k.target s h]; exact mem_aut (target_sub d' g' k.marks' h' t) hq
  unfold birthTime
  have hc : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 s.pos.ne'
  rw [ENNReal.mul_iInf_of_ne hc ENNReal.coe_ne_top]
  refine le_antisymm (le_iInf fun u => ?_) (le_iInf fun u => ?_)
  · refine iInf_le_of_le ⟨c * u.1, fun hm => u.2 ((key _).1 hm)⟩ ?_
    simp
  · have eu : c * (c⁻¹ * u.1) = u.1 := mul_inv_cancel_left₀ s.pos.ne' _
    refine iInf_le_of_le ⟨c⁻¹ * u.1, fun hm => u.2 (by rw [← eu]; exact (key _).2 hm)⟩ ?_
    rw [← ENNReal.coe_mul, eu]

theorem Cov.region (k : Cov γ A c d d') (s : Scaled c g g') (h : Fair g) {q : ℂ} (hq : q ∈ IGBlueprint.D) :
    bornRegion d g (autMap A q) = autMap A '' bornRegion d' g' q := by
  unfold bornRegion
  rw [k.birth s h hq, ENNReal.toNNReal_mul, ENNReal.toNNReal_coe, ← k.compl s h]
  exact (aut_comp A diff_subset hq).symm

end CriticalFK.P100
#print axioms CriticalFK.P100.Cov.region
