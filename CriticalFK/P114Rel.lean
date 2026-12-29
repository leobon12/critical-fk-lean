import CriticalFK.P104Cov
import CriticalFK.P104Arc
import CriticalFK.P103Relative

/-! P114: the boundary measure of a disk read in a later chart. One field `kA` whose length may be
read in every chart, one conformal map `φ` of the disk into itself, continuous on the closed disk;
on the part of the circle which `φ` sends to the circle the two boundary measures correspond.
Nothing is asked of the second field but that its boundary measure is not zero. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint MoT
open scoped ENNReal
namespace CriticalFK.P114
open S04
open MoT.Anc
open P104 (Fine LM cL)

/-- The map `φ` of the disk in half-plane coordinates. -/
def lift (φ : ℂ → ℂ) (z : ℂ) : ℂ := uncayley (φ (S04.cayley z))

theorem ball_disk : points dWin = Metric.ball (0 : ℂ) 1 := by
  ext z; rw [P88.mem_disk, mem_ball_zero_iff]

theorem conf_lift {φ : ℂ → ℂ} (h : Conf φ dWin dWin) : Conf (lift φ) hWin hWin :=
  P88.conf_uncayley.comp (h.comp P88.conf_cayley)

theorem uncayley_circle {w : ℂ} (hw : ‖w‖ = 1) (h1 : w ≠ 1) : ((uncayley w).re : ℂ) = uncayley w := by
  have h := P104.root_real (y := 1) norm_one hw h1
  have e : MoT.Sk26.rootAt 1 w = uncayley w := by
    have := P104.rootAt_mul (y := 1) norm_one w
    rwa [one_mul] at this
  rw [e] at h
  rw [h, Complex.ofReal_re]

theorem cont_uncayley {w : ℂ} (h1 : w ≠ 1) : ContinuousAt uncayley w := by
  unfold uncayley
  exact (continuousAt_const.mul (continuousAt_const.add continuousAt_id)).div
    (continuousAt_const.sub continuousAt_id) (sub_ne_zero.2 (Ne.symm h1))

/-- The part of the line which `φ` sends to the circle off the point 1. -/
def edge (φ : ℂ → ℂ) (O : Set ℂ) : Set ℝ := {x | φ (S04.cayley x) ∈ O \ {1}}

theorem cont_line {φ : ℂ → ℂ} (hc : ContinuousOn φ (Metric.closedBall 0 1)) :
    Continuous fun x : ℝ => φ (S04.cayley x) :=
  continuousOn_univ.1 (hc.comp P91.continuous_cayley.continuousOn fun x _ =>
    mem_closedBall_zero_iff.2 (show ‖S04.cayley x‖ = 1 from P91.cayley_mem x).le)

theorem edge_open {φ : ℂ → ℂ} (hc : ContinuousOn φ (Metric.closedBall 0 1)) {O : Set ℂ}
    (hO : IsOpen O) : IsOpen (edge φ O) :=
  (hO.sdiff isClosed_singleton).preimage (cont_line hc)

/-- **The edge chart.** -/
theorem edge_chart {φ : ℂ → ℂ} (h : Conf φ dWin dWin) (hc : ContinuousOn φ (Metric.closedBall 0 1))
    {O : Set ℂ} (hOφ : ∀ x, ‖x‖ = 1 → φ x ∈ O → ‖φ x‖ = 1) {I : Set ℝ} (hI : IsOpen I)
    (hIO : I ⊆ edge φ O) :
    EdgeChart (lift φ) hWin hWin I univ fun x => (lift φ x).re := by
  refine ⟨conf_lift h, S34J1.flat hI, fun x hx => ⟨mem_univ _, ?_⟩⟩
  have hx1 : ‖S04.cayley x‖ = 1 := P91.cayley_mem x
  have h2 := hOφ _ hx1 (hIO hx).1
  have h3 : φ (S04.cayley x) ≠ 1 := (hIO hx).2
  show Tendsto (lift φ) _ (𝓝 (((uncayley (φ (S04.cayley x))).re : ℝ) : ℂ))
  rw [uncayley_circle h2 h3]
  refine (cont_uncayley h3).tendsto.comp ((hc _ (mem_closedBall_zero_iff.2 hx1.le)).tendsto.comp ?_)
  refine tendsto_nhdsWithin_iff.2 ⟨P104.cont_cayley.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact mem_closedBall_zero_iff.2 (P88.cayley_lt hw).le

theorem embed_cayley : MeasurableEmbedding fun x : ℝ => S04.cayley x :=
  P91.continuous_cayley.measurableEmbedding fun _ _ h => P91.cayley_inj h

variable {γ : ℝ}

theorem LM_apply (hγ : S04.Subcritical γ) {k : HField} (H : Fine γ k) (T : Set ℂ) :
    LM γ k T = cL γ * edgeLen γ univ k {x : ℝ | S04.cayley x ∈ T} := by
  rw [P104.LM_eq hγ H, Measure.smul_apply, embed_cayley.map_apply, S34J1.rootLen_eq]; rfl

theorem half_lim (hγ : S04.Subcritical γ) {k : HField} (h : halfLength γ k ≠ 0) :
    QuantumZipper.IsVagueLimitOnR {0}ᶜ (edgeSeq γ k) (edgeLen γ {0}ᶜ k) := by
  refine S24N15C.len_lim fun h0 => h ?_
  rw [P91.halfLength_eq hγ.2.ne, h0, smul_zero]

/-- Only the existence of the limit is used here. -/
theorem LM_apply' (hγ : S04.Subcritical γ) {k : HField} (h : halfLength γ k ≠ 0) {T : Set ℂ}
    (hT : MeasurableSet T) :
    LM γ k T = cL γ * edgeLen γ {0}ᶜ k {x : ℝ | S04.cayley x ∈ T} := by
  have h0 : edgeLen γ {0}ᶜ k {0} = 0 := by
    have := (half_lim hγ h).1; rwa [compl_compl] at this
  unfold LM
  rw [Measure.map_apply P91.measurable_bd hT, P91.halfLength_eq hγ.2.ne, Measure.smul_apply, smul_eq_mul,
    show qLen γ k = edgeLen γ {0}ᶜ k from (edgeLen_half γ _ k).symm]
  show cL γ * _ = _
  congr 1
  refine measure_congr ?_
  have : ∀ᵐ x ∂edgeLen γ {0}ᶜ k, x ≠ 0 := by rw [ae_iff]; simpa using h0
  filter_upwards [this] with x hx
  show (P91.bd x ∈ T) = (S04.cayley x ∈ T)
  rw [P91.bd_ne hx]

/-- The transport off one point of the target circle. -/
theorem transport_one (hγ : S04.Subcritical γ) {kA kB : HField} (HA : Fine γ kA) {φ : ℂ → ℂ}
    (h : Conf φ dWin dWin) (hc : ContinuousOn φ (Metric.closedBall 0 1))
    (hk : kB = chg γ hWin (lift φ) kA) (hB : halfLength γ kB ≠ 0) {O : Set ℂ} (hO : IsOpen O)
    (hOφ : ∀ x, ‖x‖ = 1 → φ x ∈ O → ‖φ x‖ = 1) {S : Set ℂ} (hS : MeasurableSet S)
    (h1 : ∀ x ∈ S, ‖x‖ = 1 ∧ φ x ∈ O ∧ φ x ≠ 1 ∧ x ≠ -1 ∧ x ≠ 1) :
    LM γ kB S = LM γ kA (φ '' S) := by
  have hγ' := P90.sub_mem hγ
  let I : Set ℝ := edge φ O ∩ {0}ᶜ
  have hI : IsOpen I := (edge_open hc hO).inter isOpen_compl_singleton
  have hE := edge_chart h hc hOφ hI inter_subset_left
  obtain ⟨-, -, -, h4⟩ := S03A4.edge_chart hγ' (S34J1.flat isOpen_univ) HA.full.1.1 hE
  rw [← hk] at h4
  have h5 := (S03A4.edge_restrict (W := hWin) le_rfl (S34J1.flat hI) inter_subset_right (half_lim hγ hB)).2
  rw [Lib.N21_2.restrictField_self] at h5
  let B : Set ℝ := {x : ℝ | S04.cayley x ∈ S}
  have hBm : MeasurableSet B := P91.continuous_cayley.measurable hS
  have hBI : B ⊆ I := fun x hx => by
    obtain ⟨-, a2, a3, a4, -⟩ := h1 _ hx
    refine ⟨⟨a2, a3⟩, fun h0 => a4 ?_⟩
    rw [show x = 0 from h0]; norm_num [S04.cayley]
  rw [LM_apply' hγ hB hS, LM_apply hγ HA]
  congr 1
  have h6 := h4 B hBI hBm
  rw [h5, Measure.restrict_apply hBm, inter_eq_left.2 hBI] at h6
  refine h6.trans (congrArg _ ?_)
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨a1, a2, a3, -, -⟩ := h1 _ hx
    refine ⟨S04.cayley x, hx, ?_⟩
    show _ = S04.cayley (((uncayley (φ (S04.cayley x))).re : ℝ) : ℂ)
    rw [uncayley_circle (hOφ _ a1 a2) a3, P88.cayley_uncayley a3]
  · rintro ⟨w, hw, he⟩
    obtain ⟨a1, a2, a3, -, a5⟩ := h1 _ hw
    have e1 : S04.cayley (((uncayley w).re : ℝ) : ℂ) = w := by
      rw [uncayley_circle a1 a5, P88.cayley_uncayley a5]
    refine ⟨(uncayley w).re, by show S04.cayley _ ∈ S; rw [e1]; exact hw, ?_⟩
    show (uncayley (φ (S04.cayley (((uncayley w).re : ℝ) : ℂ)))).re = y
    rw [e1, he, P88.uncayley_cayley (by rw [Complex.ofReal_im]), Complex.ofReal_re]

/-- The half turn of the disk. -/
def halfTurn : DiskAut := ⟨(0, -1), by simp, by simp⟩

theorem halfTurn_eq (z : ℂ) : autMap halfTurn z = -z := by
  rw [P88.autMap_def]; simp [halfTurn]

theorem LM_point (hγ : S04.Subcritical γ) {k : HField} (H : Fine γ k) (z : ℂ) : LM γ k {z} = 0 :=
  (P104.LM_circle hγ H).2.2.2.1 z

/-- **The boundary measure in a later chart.** -/
theorem transport (hγ : S04.Subcritical γ) {kA kB : HField} (HA : Fine γ kA) {φ : ℂ → ℂ}
    (h : Conf φ dWin dWin) (hc : ContinuousOn φ (Metric.closedBall 0 1))
    (hk : kB = chg γ hWin (lift φ) kA) (hB : halfLength γ kB ≠ 0) {O : Set ℂ} (hO : IsOpen O)
    (hOφ : ∀ x, ‖x‖ = 1 → φ x ∈ O → ‖φ x‖ = 1) {S : Set ℂ} (hS : MeasurableSet S)
    (h1 : ∀ x ∈ S, ‖x‖ = 1 ∧ φ x ∈ O) :
    LM γ kB S = LM γ kA (φ '' S) := by
  have hγ' := P90.sub_mem hγ
  -- the two exceptional points of the source
  have hp : LM γ kB {1, -1} = 0 := by
    rw [LM_apply' hγ hB (by measurability)]
    have : {x : ℝ | S04.cayley x ∈ ({1, -1} : Set ℂ)} ⊆ {0} := by
      rintro x (hx | hx)
      · rw [P91.cayley_eq] at hx
        have h2 : 2 * Complex.I / ((x : ℂ) + Complex.I) = 0 := by linear_combination -hx
        rw [div_eq_zero_iff] at h2
        rcases h2 with h2 | h2
        · simp at h2
        · exact absurd h2 (P91.den_ne x)
      · refine P91.cayley_inj ?_
        rw [show S04.cayley x = -1 from hx]; norm_num [S04.cayley]
    have h0 : edgeLen γ {0}ᶜ kB {0} = 0 := by
      have := (half_lim hγ hB).1; rwa [compl_compl] at this
    rw [measure_mono_null this h0, mul_zero]
  have hcl : IsClosed (Metric.closedBall (0 : ℂ) 1 ∩ φ ⁻¹' {1}) :=
    hc.preimage_isClosed_of_isClosed Metric.isClosed_closedBall isClosed_singleton
  let S1 : Set ℂ := (S \ {1, -1}) \ (Metric.closedBall (0 : ℂ) 1 ∩ φ ⁻¹' {1})
  let S2 : Set ℂ := (S \ {1, -1}) ∩ (Metric.closedBall (0 : ℂ) 1 ∩ φ ⁻¹' {1})
  have m0 : MeasurableSet (S \ {1, -1}) := hS.diff (by measurability)
  have e1 : LM γ kB S1 = LM γ kA (φ '' S1) := by
    refine transport_one hγ HA h hc hk hB hO hOφ (m0.diff hcl.measurableSet) fun x hx => ?_
    obtain ⟨⟨a1, a2⟩, a3⟩ := hx
    obtain ⟨b1, b2⟩ := h1 x a1
    refine ⟨b1, b2, fun h0 => a3 ⟨mem_closedBall_zero_iff.2 b1.le, h0⟩, fun h0 => a2 (Or.inr h0), fun h0 => a2 (Or.inl h0)⟩
  have e2 : LM γ kB S2 = 0 := by
    -- turn the first disk by a half turn
    have HA' : Fine γ (P88.moved γ halfTurn kA) := HA.onto hγ' (P104.act_onto _)
    have h' : Conf (fun z => -φ z) dWin dWin := by
      have := (P88.conf_aut halfTurn).comp h
      refine ⟨h.diff.neg, fun x hx y hy hxy => h.inj hx hy (neg_injective hxy), fun x hx => ?_⟩
      rw [P88.mem_disk, norm_neg]; exact P88.mem_disk.1 (h.maps hx)
    have hk' : kB = chg γ hWin (lift fun z => -φ z) (P88.moved γ halfTurn kA) := by
      unfold P88.moved
      rw [chg_comp γ (P88.conf_act _) (conf_lift h'), hk]
      refine S03S2.chg_congr' γ (fun z hz => ?_) kA
      have h3 := h'.maps (P88.conf_cayley.maps hz)
      show uncayley (φ (S04.cayley z)) = uncayley (autMap halfTurn (S04.cayley (uncayley (-φ (S04.cayley z)))))
      rw [P88.cayley_uncayley (P88.ne_one_of (P88.mem_disk.1 h3)), halfTurn_eq, neg_neg]
    have := transport_one hγ HA' h' hc.neg hk' hB (O := -O) hO.neg (fun x hx hxO => by
      rw [norm_neg]; exact hOφ x hx (by simpa using hxO)) (m0.inter hcl.measurableSet) fun x hx => by
        obtain ⟨⟨a1, a2⟩, -, a3⟩ := hx
        obtain ⟨b1, b2⟩ := h1 x a1
        have a3 : φ x = 1 := a3
        refine ⟨b1, by simpa using b2, ?_, fun h0 => a2 (Or.inr h0), fun h0 => a2 (Or.inl h0)⟩
        rw [a3]; norm_num
    rw [show LM γ kB S2 = _ from this]
    refine measure_mono_null ?_ (LM_point hγ HA' (-1))
    rintro _ ⟨x, ⟨-, -, a3⟩, rfl⟩
    show -φ x = -1
    rw [show φ x = 1 from a3]
  have hsplit : LM γ kB S = LM γ kB S1 := by
    refine le_antisymm ?_ (measure_mono fun x hx => hx.1.1)
    calc LM γ kB S ≤ LM γ kB (S1 ∪ (S2 ∪ {1, -1})) := measure_mono fun x hx => by
          by_cases a : x ∈ ({1, -1} : Set ℂ)
          · exact Or.inr (Or.inr a)
          · by_cases b : x ∈ Metric.closedBall (0 : ℂ) 1 ∩ φ ⁻¹' {1}
            · exact Or.inr (Or.inl ⟨⟨hx, a⟩, b⟩)
            · exact Or.inl ⟨⟨hx, a⟩, b⟩
      _ ≤ LM γ kB S1 + (LM γ kB S2 + LM γ kB {1, -1}) :=
          (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
      _ = LM γ kB S1 := by rw [e2, hp, add_zero, add_zero]
  rw [hsplit, e1]
  refine le_antisymm (measure_mono (image_mono fun x hx => hx.1.1)) ?_
  have hn : LM γ kA {1, φ 1, φ (-1)} = 0 := by
    refine measure_mono_null (t := {1} ∪ ({φ 1} ∪ {φ (-1)})) (fun x hx => by
      rcases hx with k | k | k
      exacts [Or.inl k, Or.inr (Or.inl k), Or.inr (Or.inr k)]) ?_
    exact measure_union_null (LM_point hγ HA _) (measure_union_null (LM_point hγ HA _) (LM_point hγ HA _))
  refine (measure_mono (t := φ '' S1 ∪ {1, φ 1, φ (-1)}) ?_).trans
    ((measure_union_le _ _).trans (by rw [hn, add_zero]))
  rintro _ ⟨x, hx, rfl⟩
  by_cases a : x ∈ ({1, -1} : Set ℂ)
  · rcases a with rfl | a
    · exact Or.inr (by simp)
    · rw [show x = -1 from a]; exact Or.inr (by simp)
  · by_cases b : x ∈ Metric.closedBall (0 : ℂ) 1 ∩ φ ⁻¹' {1}
    · exact Or.inr (Or.inl b.2)
    · exact Or.inl ⟨x, ⟨⟨hx, a⟩, b⟩, rfl⟩

end CriticalFK.P114
