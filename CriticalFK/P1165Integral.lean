import CriticalFK.P1165Weights
import CriticalFK.P1165Node

/-! P1165: the identity at one address. The weights are functions of the generations up to the
parent, so the character of the whole field may be replaced by the character of the layer. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P1165
open S10 P38 P201 P203 P1084

/-- Valid walls of the window give side characters of norm at most one. -/
theorem norm_sideCharacter_le {W : S10.Wall} (hW : W.Valid) (s : Side) {φ : PlaneTest}
    (hs : tsupport φ ⊆ points (sideWindow W s)) : ‖sideCharacter s φ W‖ ≤ 1 :=
  P202.norm_charGaussian_le _ (P209.var_nonneg hW hs)

/-- Walls of the window whose side characters are bounded. -/
def capped (B : Set S10.Wall) (φ ψ : PlaneTest) : Set S10.Wall :=
  B ∩ ({W | ‖sideCharacter .left φ W‖ ≤ 1} ∩ {W | ‖sideCharacter .right ψ W‖ ≤ 1})

theorem measurableSet_capped {B : Set S10.Wall} (hB : MeasurableSet B) (φ ψ : PlaneTest) :
    MeasurableSet (capped B φ ψ) :=
  hB.inter ((measurableSet_le (measurable_sideCharacter .left φ).norm measurable_const).inter
    (measurableSet_le (measurable_sideCharacter .right ψ).norm measurable_const))

/-- The three weights, as functions of the shift and the wall. -/
def w0 (φ ψ : PlaneTest) (x : ℝ × S10.Wall) : ℂ := cis (x.1 * mass φ + x.1 * mass ψ)
def w1 (φ ψ : PlaneTest) (x : ℝ × S10.Wall) : ℂ :=
  if pole ∈ x.2.side .left then cis (x.1 * mass φ) * sideCharacter .right ψ x.2 else 0
def w2 (φ ψ : PlaneTest) (x : ℝ × S10.Wall) : ℂ :=
  if pole ∈ x.2.side .left then 0 else sideCharacter .left φ x.2 * cis (x.1 * mass ψ)

theorem measurable_cis_mul (r : ℝ) : Measurable fun x : ℝ × S10.Wall => cis (x.1 * r) :=
  Lib.N27_1Fin.cis_cont.measurable.comp (measurable_fst.mul_const r)

theorem measurable_w0 (φ ψ : PlaneTest) : Measurable (w0 φ ψ) :=
  Lib.N27_1Fin.cis_cont.measurable.comp
    ((measurable_fst.mul_const (mass φ)).add (measurable_fst.mul_const (mass ψ)))

theorem measurable_w1 (φ ψ : PlaneTest) : Measurable (w1 φ ψ) :=
  ((measurable_cis_mul _).mul ((measurable_sideCharacter .right ψ).comp measurable_snd)).ite
    (measurableSet_pole_left.preimage measurable_snd) measurable_const

theorem measurable_w2 (φ ψ : PlaneTest) : Measurable (w2 φ ψ) :=
  measurable_const.ite (measurableSet_pole_left.preimage measurable_snd)
    (((measurable_sideCharacter .left φ).comp measurable_snd).mul (measurable_cis_mul _))

theorem norm_w1 {B : Set S10.Wall} {φ ψ : PlaneTest} {x : ℝ × S10.Wall}
    (hx : x.2 ∈ capped B φ ψ) : ‖w1 φ ψ x‖ ≤ 1 := by
  unfold w1
  split_ifs
  · rw [norm_mul, Lib.N27_1Fin.norm_cis_one, one_mul]; exact hx.2.2
  · simp

theorem norm_w2 {B : Set S10.Wall} {φ ψ : PlaneTest} {x : ℝ × S10.Wall}
    (hx : x.2 ∈ capped B φ ψ) : ‖w2 φ ψ x‖ ≤ 1 := by
  unfold w2
  split_ifs
  · simp
  · rw [norm_mul, Lib.N27_1Fin.norm_cis_one, mul_one]; exact hx.2.1

/-- Shift and wall of an address, read from the generations of a field. -/
def readNode (U : Window) (c : ℝ) (i : ℕ) (t : List ℕ) (h : Fld U) : ℝ × S10.Wall :=
  let A := fun m => generationLayer U c m h
  (shiftAt (stateOf U c A t) (stateOf U c A (i :: t)),
    wallAt i (stateOf U c A t) (stateOf U c A (i :: t)))

/-- The event of the address, read from the generations. -/
def readEvent (U : Window) (c : ℝ) (i : ℕ) (t : List ℕ) (C : Set S10.Wall) : Set (Fld U) :=
  {h | ActOf U c (fun m => generationLayer U c m h) (i :: t)} ∩
    (fun h => (readNode U c i t h).2) ⁻¹' C

theorem layers_past (U : Window) (c : ℝ) (i : ℕ) (t : List ℕ) :
    ∀ m, m < (i :: t).length → Measurable[P1013.generationPast U c t.length]
      fun h : Fld U => generationLayer U c m h :=
  fun m hm => measurable_layer_past U c (Nat.lt_succ_iff.1 (by simpa using hm))

theorem measurable_weight {U : Window} (hU : Bornology.IsBounded (points U)) (c : ℝ) (i : ℕ)
    (t : List ℕ) {C : Set S10.Wall} (hC : MeasurableSet C) {g : ℝ × S10.Wall → ℂ}
    (hg : Measurable g) : Measurable[P1013.generationPast U c t.length]
      ((readEvent U c i t C).indicator fun h => g (readNode U c i t h)) := by
  have hA := layers_past U c i t
  have h1 := @measurable_shiftOf (Fld U) (P1013.generationPast U c t.length) U
    (fun h m => generationLayer U c m h) c i t hA
  have h2 := @measurable_wallOf (Fld U) (P1013.generationPast U c t.length) U
    (fun h m => generationLayer U c m h) hU c i t hA
  have h3 := @measurableSet_actOf (Fld U) (P1013.generationPast U c t.length) U
    (fun h m => generationLayer U c m h) c (i :: t) hA
  exact Measurable.indicator (hg.comp (Measurable.prodMk h1 h2))
    (MeasurableSet.inter h3 (h2 hC))

theorem norm_weight_le {U : Window} (c : ℝ) (i : ℕ) (t : List ℕ) {C : Set S10.Wall}
    {g : ℝ × S10.Wall → ℂ} (hg : ∀ x, x.2 ∈ C → ‖g x‖ ≤ 1) (h : Fld U) :
    ‖(readEvent U c i t C).indicator (fun h => g (readNode U c i t h)) h‖ ≤ 1 := by
  by_cases hh : h ∈ readEvent U c i t C
  · rw [indicator_of_mem hh]; exact hg _ hh.2
  · rw [indicator_of_notMem hh]; simp

/-- **The bounded side may be replaced at one address.** -/
theorem node_identity (hF : S43.U6_1a) (R : ℕ) (c : ℝ) (i : ℕ) (t : List ℕ) {B : Set S10.Wall}
    (hB : MeasurableSet B) {φ ψ : PlaneTest} (hs : Supports B φ ψ)
    (hφ : tsupport φ ⊆ points (fieldBall R)) (hψ : tsupport ψ ⊆ points (fieldBall R)) :
    ∫ h in {h | ActiveNode (fieldBall R) c h (i :: t)} ∩
        (fun h => nodeWall (fieldBall R) c h (i :: t)) ⁻¹' B,
        diskJoint R φ ψ (nodeSample R c (i :: t) h) ∂gffLaw (fieldBall R) (fun _ => c) =
      ∫ h in {h | ActiveNode (fieldBall R) c h (i :: t)} ∩
        (fun h => nodeWall (fieldBall R) c h (i :: t)) ⁻¹' B,
        diskInner R φ ψ (nodeSample R c (i :: t) h) ∂gffLaw (fieldBall R) (fun _ => c) := by
  let U := fieldBall R
  have hU : S43.BoundedDisk U := fieldBall_boundedDisk R
  let μ := gffLaw U (fun _ => c)
  let := gff_prob hU.2 c
  let C := capped B φ ψ
  have hC : MeasurableSet C := measurableSet_capped hB φ ψ
  let E : Set (Fld U) := {h | ActiveNode U c h (i :: t)} ∩ (fun h => nodeWall U c h (i :: t)) ⁻¹' B
  have hE : MeasurableSet E :=
    ((measurableSet_activeNode hF.1 U (i :: t)).preimage
      (measurable_const.prodMk measurable_id)).inter
      ((measurable_nodeSample hF R c (i :: t)).snd hB)
  let G (g : ℝ × S10.Wall → ℂ) : Fld U → ℂ :=
    (readEvent U c i t C).indicator fun h => g (readNode U c i t h)
  let L (χ : Test U) (h : Fld U) : ℂ := layerChar U χ (generationLayer U c t.length h)
  let φ' := asTest U φ
  let ψ' := asTest U ψ
  have hw0 : ∀ x : ℝ × S10.Wall, x.2 ∈ C → ‖w0 φ ψ x‖ ≤ 1 :=
    fun x _ => (Lib.N27_1Fin.norm_cis_one _).le
  have fresh (g : ℝ × S10.Wall → ℂ) (hg : Measurable g) (hb : ∀ x, x.2 ∈ C → ‖g x‖ ≤ 1)
      (χ : Test U) : ∫ h, G g h * cis (h χ) ∂μ = ∫ h, G g h * L χ h ∂μ :=
    weighted_fresh hF hU c t.length (measurable_weight hU.2 c i t hC hg)
      (norm_weight_le c i t hb) χ
  have hGm (g : ℝ × S10.Wall → ℂ) (hg : Measurable g) : Measurable (G g) :=
    (measurable_weight hU.2 c i t hC hg).mono (past_le hF hU c _) le_rfl
  have int (g : ℝ × S10.Wall → ℂ) (hg : Measurable g) (hb : ∀ x, x.2 ∈ C → ‖g x‖ ≤ 1)
      {f : Fld U → ℂ} (hf : Measurable f) (hf1 : ∀ h, ‖f h‖ ≤ 1) :
      Integrable (fun h => G g h * f h) μ :=
    Integrable.of_bound ((hGm g hg).mul hf).aestronglyMeasurable 1 (ae_of_all _ fun h => by
      rw [norm_mul]
      exact (mul_le_mul (norm_weight_le c i t hb h) (hf1 h) (norm_nonneg _) zero_le_one).trans
        (one_mul (1 : ℝ)).le)
  have hcm (χ : Test U) : Measurable fun h : Fld U => cis (h χ) :=
    Lib.N27_1Fin.cis_cont.measurable.comp (LQGMetric.measurable_distOn_apply χ)
  have hLm (χ : Test U) : Measurable (L χ) :=
    (measurable_layerChar hU.2 χ).comp (generationLayer_reveals hF hU c t.length).meas
  have hcis (x y : ℝ) : cis (x + y) = cis x * cis y := by
    unfold cis
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  -- on a good sample the event and the node are the ones read from the layers
  have hread : ∀ᵐ h ∂μ, Good U c h ∧ (h ∈ E ↔ h ∈ readEvent U c i t C) ∧
      (h ∈ E → readNode U c i t h = (nodeShift U c h (i :: t), nodeWall U c h (i :: t))) := by
    filter_upwards [ae_good hF hU c] with h hg
    have hr := node_read hg.cells (i :: t)
    have hn (ha : ActiveNode U c h (i :: t)) : readNode U c i t h =
        (nodeShift U c h (i :: t), nodeWall U c h (i :: t)) := by
      have h1 := hr.2 ha
      have h2 := (node_read hg.cells t).2 ha.1
      change (shiftAt _ _, wallAt i _ _) = (shiftAt (nodeState U c h t) (nodeState U c h (i :: t)),
        wallAt i (nodeState U c h t) (nodeState U c h (i :: t)))
      rw [h1, h2]
    refine ⟨hg, ⟨fun hh => ⟨hr.1.1 hh.1, ?_⟩, fun hh => ?_⟩, fun hh => hn hh.1⟩
    · change (readNode U c i t h).2 ∈ C
      rw [hn hh.1]
      have hW := good_valid hU.2 hg (List.cons_ne_nil i t) hh.1
      exact ⟨hh.2, norm_sideCharacter_le hW .left (hs _ hh.2).1,
        norm_sideCharacter_le hW .right (hs _ hh.2).2⟩
    · have ha := hr.1.2 hh.1
      have h3 : (readNode U c i t h).2 ∈ C := hh.2
      rw [hn ha] at h3
      exact ⟨ha, h3.1⟩
  have left : ∫ h in E, diskJoint R φ ψ (nodeSample R c (i :: t) h) ∂μ =
      ∫ h, G (w0 φ ψ) h * cis (h (φ' + ψ')) ∂μ := by
    rw [← integral_indicator hE]
    refine integral_congr_ae ?_
    filter_upwards [hread] with h ⟨_, he, hn⟩
    by_cases hh : h ∈ E
    · simp only [G]
      rw [indicator_of_mem hh, indicator_of_mem (he.1 hh), hn hh]
      change cis ((h φ' + nodeShift U c h (i :: t) * mass φ) + (h ψ' + nodeShift U c h (i :: t) * mass ψ)) =
        cis (nodeShift U c h (i :: t) * mass φ + nodeShift U c h (i :: t) * mass ψ) *
          cis (h (φ' + ψ'))
      rw [map_add, ← hcis]
      congr 1
      ring
    · simp only [G]
      rw [indicator_of_notMem hh, indicator_of_notMem fun h' => hh (he.2 h'), zero_mul]
  have right : ∫ h in E, diskInner R φ ψ (nodeSample R c (i :: t) h) ∂μ =
      ∫ h, (G (w1 φ ψ) h * cis (h φ') + G (w2 φ ψ) h * cis (h ψ')) ∂μ := by
    rw [← integral_indicator hE]
    refine integral_congr_ae ?_
    filter_upwards [hread] with h ⟨_, he, hn⟩
    by_cases hh : h ∈ E
    · simp only [G]
      rw [indicator_of_mem hh, indicator_of_mem (he.1 hh), indicator_of_mem (he.1 hh), hn hh]
      change (if pole ∈ (nodeWall U c h (i :: t)).side .left then
        cis (h φ' + nodeShift U c h (i :: t) * mass φ) *
          sideCharacter .right ψ (nodeWall U c h (i :: t)) else
        sideCharacter .left φ (nodeWall U c h (i :: t)) *
          cis (h ψ' + nodeShift U c h (i :: t) * mass ψ)) = _
      unfold w1 w2
      dsimp only
      split_ifs
      · rw [hcis]; ring
      · rw [hcis]; ring
    · simp only [G]
      rw [indicator_of_notMem hh, indicator_of_notMem fun h' => hh (he.2 h'),
        indicator_of_notMem fun h' => hh (he.2 h')]
      simp
  change ∫ h in E, _ ∂μ = ∫ h in E, _ ∂μ
  have b1 : ∀ x : ℝ × S10.Wall, x.2 ∈ C → ‖w1 φ ψ x‖ ≤ 1 := fun x hx => norm_w1 hx
  have b2 : ∀ x : ℝ × S10.Wall, x.2 ∈ C → ‖w2 φ ψ x‖ ≤ 1 := fun x hx => norm_w2 hx
  have c1 (χ : Test U) : ∀ h : Fld U, ‖cis (h χ)‖ ≤ 1 := fun h => (Lib.N27_1Fin.norm_cis_one _).le
  have l1 (χ : Test U) : ∀ h : Fld U, ‖L χ h‖ ≤ 1 := fun h => norm_layerChar_le hU.2 χ _
  have m1 := measurable_w1 φ ψ
  have m2 := measurable_w2 φ ψ
  rw [left, right, fresh _ (measurable_w0 φ ψ) hw0,
    integral_add (int _ m1 b1 (hcm φ') (c1 φ')) (int _ m2 b2 (hcm ψ') (c1 ψ')),
    fresh _ m1 b1, fresh _ m2 b2,
    ← integral_add (int _ m1 b1 (hLm φ') (l1 φ')) (int _ m2 b2 (hLm ψ') (l1 ψ'))]
  refine integral_congr_ae ?_
  filter_upwards [hread] with h ⟨hg, he, hn⟩
  by_cases hh : h ∈ E
  · simp only [G]
    rw [indicator_of_mem (he.1 hh), indicator_of_mem (he.1 hh), indicator_of_mem (he.1 hh), hn hh]
    have hk := node_split hU.2 hg hh.1 hφ hψ (hs _ hh.2).1 (hs _ hh.2).2
    refine hk.trans ?_
    unfold w1 w2
    dsimp only
    split_ifs
    · rw [zero_mul, add_zero]
    · rw [zero_mul, zero_add]
  · simp only [G]
    rw [indicator_of_notMem fun h' => hh (he.2 h'), indicator_of_notMem fun h' => hh (he.2 h'),
      indicator_of_notMem fun h' => hh (he.2 h')]
    simp

end CriticalFK.P1165
