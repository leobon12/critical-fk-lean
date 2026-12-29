import CriticalFK.P1241Phase
import CriticalFK.P1241Level
import CriticalFK.P203GenerationRecovery

/-! P1241: the identity at one address, in one boundary phase. The generations recover the field
along a subsequence; finitely many signs are averaged before each limit. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1241
open S10 P38 P201 P203 P1084 P1165 P1166

theorem cis_add (x y : ℝ) : cis (x + y) = cis x * cis y := by
  unfold cis
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem cis_sum {ι : Type} (F : Finset ι) (f : ι → ℝ) : cis (∑ u ∈ F, f u) = ∏ u ∈ F, cis (f u) := by
  induction F using Finset.induction_on with
  | empty => simp [cis]
  | insert u F hu ih => rw [Finset.sum_insert hu, Finset.prod_insert hu, cis_add, ih]

theorem cos_flip (s u : List ℕ) (x : ℝ) :
    Real.cos (2 * heightGap * flip s u * x) = Real.cos (2 * heightGap * x) := by
  unfold flip
  split_ifs
  · rw [← Real.cos_neg]; congr 1; ring
  · congr 1; ring

/-- Addresses with small code and bounded depth, without the counted one. -/
def box (s : List ℕ) (n N : ℕ) : Finset (List ℕ) :=
  ((Finset.range N).preimage Encodable.encode Encodable.encode_injective.injOn).filter
    fun u => u.length ≤ n + 1 ∧ u ≠ s

theorem mem_box {s u : List ℕ} {n N : ℕ} :
    u ∈ box s n N ↔ Encodable.encode u < N ∧ u.length ≤ n + 1 ∧ u ≠ s := by
  simp [box]

theorem self_notMem_box (s : List ℕ) (n N : ℕ) : s ∉ box s n N := fun h => (mem_box.1 h).2.2 rfl

/-- **The identity at one address.** -/
theorem node_char (hF : S43.U6_1a) (hD : DiskSignFactorization) (p e : Bool) (R i : ℕ) (t : List ℕ)
    {B : Set S10.Wall} (hB : MeasurableSet B) {s : Side} {χ : PlaneTest}
    (hχ : tsupport χ ⊆ points (fieldBall R)) (hs : SideSupport B s χ)
    {a : S10.Wall → ℂ} (ha : Measurable a) (ha1 : ∀ W, ‖a W‖ ≤ 1) :
    ∫ h in {h | i :: t ≠ [] ∧ ActiveNode (fieldBall R) (diskBoundary p e) h (i :: t)} ∩
        (fun h => nodeWall (fieldBall R) (diskBoundary p e) h (i :: t)) ⁻¹' B,
        a (nodeWall (fieldBall R) (diskBoundary p e) h (i :: t)) *
          cis (h (asTest (fieldBall R) χ) +
            nodeShift (fieldBall R) (diskBoundary p e) h (i :: t) * mass χ)
        ∂gffLaw (fieldBall R) (fun _ => diskBoundary p e) =
      ∫ h in {h | i :: t ≠ [] ∧ ActiveNode (fieldBall R) (diskBoundary p e) h (i :: t)} ∩
        (fun h => nodeWall (fieldBall R) (diskBoundary p e) h (i :: t)) ⁻¹' B,
        a (nodeWall (fieldBall R) (diskBoundary p e) h (i :: t)) *
          levelPhase s χ (nodeWall (fieldBall R) (diskBoundary p e) h (i :: t)) *
          (loopChar χ (unmarked (signedDiskSystem (fieldBall R) (diskBoundary p e) h))
            (nodeWall (fieldBall R) (diskBoundary p e) h (i :: t)).loop : ℂ)
        ∂gffLaw (fieldBall R) (fun _ => diskBoundary p e) := by
  let U := fieldBall R
  have hU : S43.BoundedDisk U := fieldBall_boundedDisk R
  let m : ℤ := (if p then 1 else 0) + if e then 2 else 0
  let c := diskBoundary p e
  have hc : c = integerHeight m := rfl
  let μ := gffLaw U (fun _ => c)
  let : IsProbabilityMeasure μ := gff_prob hU.2 c
  let s0 := i :: t
  have hn : s0 ≠ [] := List.cons_ne_nil i t
  let W : Fld U → S10.Wall := fun h => nodeWall U c h s0
  have hW : Measurable W := (measurable_nodeSample hF R c s0).snd
  let O : Set (Fld U) := {h | s0 ≠ [] ∧ ActiveNode U c h s0}
  have hO : MeasurableSet O := measurableSet_nodeActive hF R c s0
  let T : Fld U → UnsignedTree := fun h => unsignedTree (signedDiskSystem U c h)
  let σ : Fld U → ℕ → Bool := fun h n => slotSign (signedDiskSystem U c h) n
  have hfair : Fair μ T σ := fair_field hF hD hU c
  let q : List ℕ → ℕ := Encodable.encode
  have hOT : O = {h | (T h (q s0)).isSome} := by
    ext h; exact (slot_iff s0).symm
  let φ := asTest U χ
  -- weights
  let κ : S10.Wall → ℂ := B.indicator fun V => a V * levelPhase s χ V
  have hκ : Measurable κ := (ha.mul (measurable_levelPhase s χ)).indicator hB
  have hκ1 (V) : ‖κ V‖ ≤ 1 := by
    by_cases hV : V ∈ B
    · rw [show κ V = a V * levelPhase s χ V from indicator_of_mem hV _]
      exact norm_weight_mul (ha1 V) (norm_levelPhase s χ V).le
    · rw [show κ V = 0 from indicator_of_notMem hV _]; simp
  let K : UnsignedTree → Bool → ℂ := fun τ b => κ (wallOf m i t.length (slotLoop τ (q s0)) b)
  have hK (b) : Measurable fun τ => K τ b :=
    hκ.comp ((measurable_wallOf' m i t.length b).comp (measurable_slotLoop _))
  let r : List ℕ → UnsignedTree → ℝ := fun u τ =>
    2 * heightGap * flip s0 u * awayMass χ (slotLoop τ (q u)) (slotLoop τ (q s0))
  have hr (u) : Measurable (r u) :=
    ((measurable_awayMass χ).comp
      ((measurable_slotLoop _).prodMk (measurable_slotLoop _))).const_mul _
  let X : Finset (List ℕ) → Fld U → ℂ := fun F h => K (T h) (σ h (q s0)) *
    ∏ u ∈ F, (if (T h (q u)).isSome then cis (sg (σ h (q u)) * r u (T h)) else 1)
  let Y : Finset (List ℕ) → Fld U → ℂ := fun F h => K (T h) (σ h (q s0)) *
    ∏ u ∈ F, (if (T h (q u)).isSome then (Real.cos (r u (T h)) : ℂ) else 1)
  have hXY (F) (hF' : s0 ∉ F) : ∫ h in O, X F h ∂μ = ∫ h in O, Y F h ∂μ := by
    rw [hOT]
    exact fair_finset hfair Encodable.encode_injective hF' hK (fun _ _ => hκ1 _) hr
  -- measurability and bounds
  have hbool {k : UnsignedTree → Bool → ℂ} (hk : ∀ b, Measurable fun τ => k τ b) (n : ℕ) :
      Measurable fun h => k (T h) (σ h n) := by
    have h : Measurable fun y : UnsignedTree × Bool => k y.1 y.2 :=
      measurable_from_prod_countable_left hk
    exact h.comp (hfair.tree.prodMk ((measurable_pi_apply n).comp hfair.sign))
  have hocc (u) : MeasurableSet {h | (T h (q u)).isSome} := hfair.tree (measurableSet_occupied _)
  have hXm (F) : Measurable (X F) := by
    refine (hbool hK _).mul (Finset.measurable_fun_prod _ fun u _ => ?_)
    exact (hbool (k := fun τ b => cis (sg b * r u τ)) (fun b =>
      Lib.N27_1Fin.cis_cont.measurable.comp ((hr u).const_mul _)) _).ite (hocc u) measurable_const
  have hYm (F) : Measurable (Y F) := by
    refine (hbool hK _).mul (Finset.measurable_fun_prod _ fun u _ => ?_)
    exact (Complex.measurable_ofReal.comp (Real.measurable_cos.comp
      ((hr u).comp hfair.tree))).ite (hocc u) measurable_const
  have hX1 (F h) : ‖X F h‖ ≤ 1 := by
    refine norm_weight_mul (hκ1 _) ?_
    rw [norm_prod]
    refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun u _ => ?_
    split_ifs
    · exact (Lib.N27_1Fin.norm_cis_one _).le
    · simp
  have hY1 (F h) : ‖Y F h‖ ≤ 1 := by
    refine norm_weight_mul (hκ1 _) ?_
    rw [norm_prod]
    refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun u _ => ?_
    split_ifs
    · rw [Complex.norm_real]; exact Real.abs_cos_le_one _
    · simp
  -- reading the slots at a good sample
  have hread {h : Fld U} (hf : Fine U c h) (hh : h ∈ O) : K (T h) (σ h (q s0)) = κ (W h) := by
    change κ (wallOf m i t.length (slotLoop (T h) (q s0)) (σ h (q s0))) = _
    rw [show slotLoop (T h) (q s0) = (nodeWall U c h s0).loop from slot_loop hh,
      show σ h (q s0) = pos U c h s0 from slot_sign hh]
    exact congrArg κ (nodeWall_eq (m := m) hf.good hh.2).symm
  have hreadr {h : Fld U} (hh : h ∈ O) {u : List ℕ} (hu : u ≠ [] ∧ ActiveNode U c h u) :
      r u (T h) = 2 * heightGap * flip s0 u *
        awayMass χ (nodeWall U c h u).loop (nodeWall U c h s0).loop := by
    change 2 * heightGap * flip s0 u *
      awayMass χ (slotLoop (T h) (q u)) (slotLoop (T h) (q s0)) = _
    rw [show slotLoop (T h) (q s0) = (nodeWall U c h s0).loop from slot_loop hh,
      show slotLoop (T h) (q u) = (nodeWall U c h u).loop from slot_loop hu]
  let b : S10.Wall → ℂ := B.indicator a
  have hb : Measurable b := ha.indicator hB
  have hb1 (V) : ‖b V‖ ≤ 1 := by
    by_cases hV : V ∈ B
    · rw [show b V = a V from indicator_of_mem hV _]; exact ha1 V
    · rw [show b V = 0 from indicator_of_notMem hV _]; simp
  have hXread {h : Fld U} (hf : Fine U c h) (hh : h ∈ O) {F : Finset (List ℕ)} (hF0 : s0 ∉ F)
      (hF1 : anc s0 ⊆ insert s0 F) : X F h = b (W h) * cis (nodeShift U c h s0 * mass χ +
        c * mass χ + ∑ u ∈ insert s0 F, nodeTerm U c h χ u) := by
    change K (T h) (σ h (q s0)) * _ = _
    rw [hread hf hh]
    by_cases hV : W h ∈ B
    · rw [finite_identity hU.2 hf hh.2 hχ (hs _ hV) hF1, Finset.erase_insert hF0, cis_add, cis_sum,
        show κ (W h) = a (W h) * levelPhase s χ (W h) from indicator_of_mem hV _,
        show b (W h) = a (W h) from indicator_of_mem hV _, mul_assoc]
      congr 2
      refine Finset.prod_congr rfl fun u _ => ?_
      by_cases hu : u ≠ [] ∧ ActiveNode U c h u
      · rw [ite_eq_left ((slot_iff u).2 hu), ite_eq_left hu, hreadr hh hu,
          show σ h (q u) = pos U c h u from slot_sign hu]
      · rw [ite_eq_right fun h' => hu ((slot_iff u).1 h'), ite_eq_right hu]
        simp [cis]
    · rw [show κ (W h) = 0 from indicator_of_notMem hV _,
        show b (W h) = 0 from indicator_of_notMem hV _, zero_mul, zero_mul]
  -- the generations recover the field
  obtain ⟨ns, hns, hrec⟩ := (generation_error_tendstoInMeasure hF hU c φ).exists_seq_tendsto_ae
  let g : ℕ → Fld U → ℝ := fun j h => generationScalar U c φ (ns j) (generationLayer U c (ns j) h)
  have hgm (j) : Measurable (g j) := (measurable_generationScalar hU.2 c φ (ns j)).comp
    (generationLayer_reveals hF hU c (ns j)).meas
  have hgeq {h : Fld U} (hf : Fine U c h) (j) :
      g j h = ∫ z, layerMean U (generationLayer U c (ns j) h) z * χ z := by
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    rw [clip_eq (mean_abs (generationBound_nonneg c (ns j)) (hf.good.bound (ns j)) z),
      Lib.N2_3.coe_asTest χ hχ]
  have hsh : Measurable fun h : Fld U => nodeShift U c h s0 :=
    (measurable_nodeSample hF R c s0).fst.snd
  let Z : (Fld U → ℝ) → Fld U → ℂ := fun f h =>
    b (W h) * cis (f h + nodeShift U c h s0 * mass χ)
  have hZm {f : Fld U → ℝ} (hf : Measurable f) : Measurable (Z f) :=
    (hb.comp hW).mul (Lib.N27_1Fin.cis_cont.measurable.comp (hf.add (hsh.mul_const _)))
  have hZ1 (f h) : ‖Z f h‖ ≤ 1 := norm_weight_mul (hb1 _) (Lib.N27_1Fin.norm_cis_one _).le
  have hfine : ∀ᵐ h ∂μ.restrict O, Fine U c h ∧ h ∈ O := by
    filter_upwards [ae_restrict_of_ae (ae_fine hF hU c), ae_restrict_mem hO] with h h1 h2
    exact ⟨h1, h2⟩
  have hdct {f : ℕ → Fld U → ℂ} {f' : Fld U → ℂ} (hm' : ∀ j, Measurable (f j))
      (h1 : ∀ j h, ‖f j h‖ ≤ 1)
      (hl : ∀ᵐ h ∂μ.restrict O, Tendsto (fun j => f j h) atTop (𝓝 (f' h))) :
      Tendsto (fun j => ∫ h in O, f j h ∂μ) atTop (𝓝 (∫ h in O, f' h ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun j => (hm' j).aestronglyMeasurable) (integrable_const _)
      (fun j => ae_of_all _ (h1 j)) hl
  have lim1 (j) (hj : s0.length ≤ ns j + 1) :
      Tendsto (fun N => ∫ h in O, X (box s0 (ns j) N) h ∂μ) atTop
        (𝓝 (∫ h in O, Z (g j) h ∂μ)) := by
    refine hdct (fun N => hXm _) (fun N => hX1 _) ?_
    filter_upwards [hfine] with h ⟨hf, hh⟩
    have hmem (u : List ℕ) (hu : u.length ≤ ns j + 1) :
        ∀ᶠ N in atTop, u ∈ insert s0 (box s0 (ns j) N) := by
      filter_upwards [eventually_gt_atTop (Encodable.encode u)] with N hN
      by_cases h0 : u = s0
      · exact h0 ▸ Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (mem_box.2 ⟨hN, hu, h0⟩)
    have h1 := sum_tendsto hf hχ (ns j) (F := fun N => insert s0 (box s0 (ns j) N))
      (fun N u hu => by
        rcases Finset.mem_insert.1 hu with rfl | hu
        · exact hj
        · exact (mem_box.1 hu).2.1) (fun u _ hu => hmem u hu)
    have h2 := (Lib.N27_1Fin.cis_cont.tendsto _).comp
      (h1.const_add (nodeShift U c h s0 * mass χ + c * mass χ))
    have h3 := h2.const_mul (b (W h))
    have h4 : b (W h) * cis (nodeShift U c h s0 * mass χ + c * mass χ +
        ((∫ z, layerMean U (generationLayer U c (ns j) h) z * χ z) - c * mass χ)) = Z (g j) h := by
      change _ = b (W h) * cis (g j h + nodeShift U c h s0 * mass χ)
      rw [hgeq hf j]
      congr 2
      ring
    rw [h4] at h3
    refine h3.congr' ?_
    have h5 : ∀ᶠ N in atTop, ∀ u ∈ anc s0, u ∈ insert s0 (box s0 (ns j) N) :=
      (Finset.eventually_all _).2 fun u hu => hmem u ((mem_anc.1 hu).2.length_le.trans hj)
    filter_upwards [h5] with N hN
    exact (hXread hf hh (self_notMem_box _ _ _) hN).symm
  have lim2 : Tendsto (fun j => ∫ h in O, Z (g j) h ∂μ) atTop
      (𝓝 (∫ h in O, Z (fun h => h φ) h ∂μ)) := by
    refine hdct (fun j => hZm (hgm j)) (fun j => hZ1 _) ?_
    filter_upwards [ae_restrict_of_ae hrec] with h hh
    have h1 : Tendsto (fun j => g j h) atTop (𝓝 (h φ)) := by
      have h0 : Tendsto (fun _ : ℕ => h φ) atTop (𝓝 (h φ)) := tendsto_const_nhds
      simpa only [sub_sub_cancel, sub_zero, g] using h0.sub hh
    exact ((Lib.N27_1Fin.cis_cont.tendsto _).comp (h1.add_const _)).const_mul _
  -- a diagonal sequence of finite sets of addresses
  have hchoice (j : ℕ) : ∃ N, j ≤ N ∧ (s0.length ≤ ns j + 1 →
      dist (∫ h in O, X (box s0 (ns j) N) h ∂μ) (∫ h in O, Z (g j) h ∂μ) < 1 / ((j : ℝ) + 1)) := by
    by_cases hj : s0.length ≤ ns j + 1
    · obtain ⟨N, h1, h2⟩ := ((eventually_ge_atTop j).and
        ((lim1 j hj).eventually (Metric.ball_mem_nhds _ Nat.one_div_pos_of_nat))).exists
      exact ⟨N, h1, fun _ => h2⟩
    · exact ⟨j, le_rfl, fun h => (hj h).elim⟩
  choose N hN1 hN2 using hchoice
  let F : ℕ → Finset (List ℕ) := fun j => box s0 (ns j) (N j)
  have hnsge (j : ℕ) : j ≤ ns j := hns.id_le j
  have limX : Tendsto (fun j => ∫ h in O, X (F j) h ∂μ) atTop
      (𝓝 (∫ h in O, Z (fun h => h φ) h ∂μ)) := by
    refine tendsto_of_tendsto_of_dist lim2 ?_
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    filter_upwards [eventually_ge_atTop s0.length] with j hj
    rw [dist_comm]
    exact (hN2 j (by have := hnsge j; omega)).le
  have hFtop : Tendsto (fun j => insert s0 (F j)) atTop atTop := by
    refine tendsto_atTop.2 fun S => ?_
    have h5 : ∀ᶠ j in atTop, ∀ u ∈ S, u ∈ insert s0 (F j) := by
      refine (Finset.eventually_all _).2 fun u _ => ?_
      filter_upwards [eventually_gt_atTop (Encodable.encode u), eventually_ge_atTop u.length]
        with j h1 h2
      by_cases h0 : u = s0
      · exact h0 ▸ Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (mem_box.2 ⟨h1.trans_le (hN1 j),
          by have := hnsge j; omega, h0⟩)
    exact h5
  have limY : Tendsto (fun j => ∫ h in O, Y (F j) h ∂μ) atTop
      (𝓝 (∫ h in O, κ (W h) *
        (loopChar χ (unmarked (signedDiskSystem U c h)) (W h).loop : ℂ) ∂μ)) := by
    refine hdct (fun j => hYm _) (fun j => hY1 _) ?_
    filter_upwards [hfine, ae_restrict_of_ae (ae_signedDiskSystem_valid_phase hF hU p e)]
      with h ⟨hf, hh⟩ hv
    have hd : 0 < (W h).loop.diameter :=
      P38.simple_loop_positive_diameter (good_valid hU.2 hf.good hn hh.2).1
    have h1 := (loopChar_nodes χ hv hd).comp hFtop
    have h2 := ((Complex.continuous_ofReal.tendsto _).comp h1).const_mul (κ (W h))
    refine h2.congr fun j => ?_
    change κ (W h) * ((∏ u ∈ insert s0 (F j), _ : ℝ) : ℂ) = K (T h) (σ h (q s0)) * _
    rw [hread hf hh, Finset.prod_insert (self_notMem_box _ _ _),
      ite_eq_left (show s0 ≠ [] ∧ ActiveNode U (diskBoundary p e) h s0 from hh)]
    have h3 : loopCos χ (W h).loop (nodeWall U c h s0).loop = 1 := by
      change loopCos χ (W h).loop (W h).loop = 1
      rw [loopCos, awayMass, ite_eq_left rfl, mul_zero, Real.cos_zero]
    rw [show loopCos χ (W h).loop (nodeWall U (diskBoundary p e) h s0).loop = 1 from h3, one_mul,
      Complex.ofReal_prod]
    congr 1
    refine Finset.prod_congr rfl fun u _ => ?_
    by_cases hu : u ≠ [] ∧ ActiveNode U c h u
    · rw [ite_eq_left ((slot_iff u).2 hu), hreadr hh hu, cos_flip,
        ite_eq_left (show u ≠ [] ∧ ActiveNode U (diskBoundary p e) h u from hu)]
      rfl
    · rw [ite_eq_right fun h' => hu ((slot_iff u).1 h'),
        ite_eq_right (show ¬ (u ≠ [] ∧ ActiveNode U (diskBoundary p e) h u) from hu),
        Complex.ofReal_one]
  have hmain : ∫ h in O, Z (fun h => h φ) h ∂μ = ∫ h in O, κ (W h) *
      (loopChar χ (unmarked (signedDiskSystem U c h)) (W h).loop : ℂ) ∂μ := by
    refine tendsto_nhds_unique limX (limY.congr fun j => ?_)
    exact (hXY (F j) (self_notMem_box _ _ _)).symm
  have hWB : MeasurableSet (W ⁻¹' B) := hW hB
  change ∫ h in O ∩ W ⁻¹' B, a (W h) * cis (h φ + nodeShift U c h s0 * mass χ) ∂μ =
    ∫ h in O ∩ W ⁻¹' B, a (W h) * levelPhase s χ (W h) *
      (loopChar χ (unmarked (signedDiskSystem U c h)) (W h).loop : ℂ) ∂μ
  rw [← setIntegral_indicator hWB, ← setIntegral_indicator hWB]
  refine Eq.trans (Eq.trans ?_ hmain) ?_
  · refine integral_congr_ae (ae_of_all _ fun h => ?_)
    change _ = B.indicator a (W h) * _
    by_cases hV : W h ∈ B
    · rw [indicator_of_mem (show h ∈ W ⁻¹' B from hV), indicator_of_mem hV]
    · rw [indicator_of_notMem (show h ∉ W ⁻¹' B from hV), indicator_of_notMem hV, zero_mul]
  · refine integral_congr_ae (ae_of_all _ fun h => ?_)
    change B.indicator (fun V => a V * levelPhase s χ V) (W h) * _ = _
    by_cases hV : W h ∈ B
    · rw [indicator_of_mem (show h ∈ W ⁻¹' B from hV), indicator_of_mem hV]
    · rw [indicator_of_notMem (show h ∉ W ⁻¹' B from hV), indicator_of_notMem hV, zero_mul]

end CriticalFK.P1241
