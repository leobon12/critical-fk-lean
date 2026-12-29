import CriticalFK.P654Loops
import CriticalFK.P485Mesh
import CriticalFK.P913Ranks

/-! P654: `S48.FanMesh` (p. 110): the negative cells of a fan from the power sums, and the assembly. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P654
open S48 S04 S06
open P485 (Nice px Rul)
open IGBlueprint (points dWin)

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {z : Z}
  {p : ℝ} {H : DiskState → ℝ≥0∞}

/-- What is used at every node of a fan. -/
structure Good (T : TreeSpace Ω) (H : DiskState → ℝ≥0∞) (ω : Ω) : Prop where
  nice : Nice T H ω
  node : P913.NodeGood T ω
  kids : ∀ n, RegularDisk (T.disk (T.shift n ω))
  metric : InteriorMetric (points dWin) (px T ω)
  low : ∀ n : ℕ, 0 < lowerCost (points dWin) (px T ω) (1 / ((n : ℝ) + 1) / 2)

lemma given_fst (Φ : FanSpace T Z) (z : Z) (a : List ℕ) (i : ℕ) :
    (Φ.given z a i).1.1 = (T.disk (T.shift (bySize (Φ.path z a) i) (Φ.node z a))).1.1 := by
  unfold FanSpace.given; dsimp only; split_ifs <;> rfl

lemma given_snd (Φ : FanSpace T Z) (z : Z) (a : List ℕ) (i : ℕ) :
    (Φ.given z a i).2 = (T.disk (T.shift (bySize (Φ.path z a) i) (Φ.node z a))).2 := by
  unfold FanSpace.given; dsimp only; split_ifs <;> rfl

lemma geo_of (h : ∀ a, Good T H (Φ.node z a)) (hd : ∀ a i, T.disk (Φ.node z (a ++ [i])) = Φ.given z a i) : Geo Φ z where
  step a := (h a).nice.geo
  some a i := (h a).nice.geo.2.2.2.2.2.2.2.2.1 _ (((h a).node.2.2.2 _).2 ⟨i, rfl⟩)
  inj a := (h a).node.2.2.1
  field a i := by rw [hd, given_fst]
  loops a i := by rw [hd, given_snd]
  kid a i := (h a).kids _

lemma size_pos (h : Geo Φ z) (a b : List ℕ) : 0 < Φ.sizeFrom z a b := by
  induction b generalizing a with
  | nil => exact one_pos
  | cons i b ih => exact mul_pos (P485.per_pos (h.step a) (h.some a i)) (ih _)

/-- The rule for the lengths of paths, for every cell of the fan, seen from the node `a`. -/
lemma rul_view (h : ∀ a, Good T H (Φ.node z a)) (hG : Geo Φ z) (a b : List ℕ) :
    Rul (px T (Φ.node z a)) (px T (Φ.node z (a ++ b))) (Φ.viewFrom z a b) (Φ.sizeFrom z a b ^ xi0) := by
  induction b generalizing a with
  | nil =>
    have := P485.rul_id (D := px T (Φ.node z a))
    rw [List.append_nil]
    change Rul _ _ id ((1 : ℝ) ^ xi0)
    rwa [Real.one_rpow]
  | cons i b ih =>
    have h0 := (h a).nice
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (hG.some a i)
    have hl := P485.per_pos h0.geo (hG.some a i)
    have e := (P485.piece_jump h0.geo hc).1
    have h1 := h0.prox _ c hc
    rw [e] at h1
    have h2 := P485.rul_step (D' := px T (T.shift (num Φ z a i) (Φ.node z a))) h1 (h0.scale _ hl) (Real.rpow_nonneg hl.le _)
    have ef : px T (T.shift (num Φ z a i) (Φ.node z a)) = px T (Φ.node z (a ++ [i])) := by
      change unitProxy 2 (T.disk _).1.1.1 = unitProxy 2 (T.disk _).1.1.1
      rw [hG.field a i]
    rw [ef] at h2
    have h3 := h2.comp (ih (a ++ [i])) (Real.rpow_nonneg hl.le _) (hG.chart a i).conf (viewFrom_chart Φ z hG.chart _ b).conf
    rw [← Real.mul_rpow hl.le (size_pos hG _ b).le, List.append_assoc] at h3
    exact h3

/-- **Below every node only finitely many negative cells are large.** -/
lemma negative_finite (h : ∀ a, Good T H (Φ.node z a)) (hG : Geo Φ z) (hp : 0 < p) (a : List ℕ)
    (hs : ∑' b : List ℕ, (if Negative Φ z a b then ENNReal.ofReal (Φ.sizeFrom z a b ^ p) *
      H (T.disk (Φ.node z (a ++ b))).1.1 ^ (p / xi0) else 0) ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    {b | Negative Φ z a b ∧ ENNReal.ofReal ε ≤ ediam (Φ.viewFrom z a b '' closedBall 0 1)}.Finite := by
  have hx : 0 < xi0 := gamma0_spec.2.2.1
  have hM : 0 < p / xi0 := div_pos hp hx
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨x, hx0, hx1⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ((h a).low n)
  have ht : (0 : ℝ) < x := by exact_mod_cast hx0
  refine (ENNReal.finite_const_le_of_tsum_ne_top hs (ε := ENNReal.ofReal ((x : ℝ) / 8) ^ (p / xi0))
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (by positivity)) ENNReal.ofReal_ne_top).ne').subset ?_
  rintro b ⟨h1, h2⟩
  by_contra h3
  have hl := size_pos hG a b
  have h4 : ENNReal.ofReal (Φ.sizeFrom z a b ^ xi0) * H (T.disk (Φ.node z (a ++ b))).1.1 ≤ ENNReal.ofReal ((x : ℝ) / 8) := by
    rw [mem_ofPred_eq, not_le, ite_eq_left h1] at h3
    have e : ENNReal.ofReal (Φ.sizeFrom z a b ^ p) = ENNReal.ofReal (Φ.sizeFrom z a b ^ xi0) ^ (p / xi0) := by
      rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hl _), ← Real.rpow_mul hl.le, mul_div_cancel₀ _ hx.ne']
    rw [e, ← ENNReal.mul_rpow_of_nonneg _ _ hM.le] at h3
    exact ((ENNReal.rpow_lt_rpow_iff hM).1 h3).le
  have hC := viewFrom_chart Φ z hG.chart a b
  have := P485.cell_small (ε := 1 / ((n : ℝ) + 1)) (by positivity) ht hC.conf hC.cont (Real.rpow_pos_of_pos hl _)
    (rul_view h hG a b) (h a).metric (by rwa [ENNReal.ofReal_coe_nnreal]) (h (a ++ b)).nice.image h4
  exact absurd h2 (not_le.2 (this.trans_le (ENNReal.ofReal_le_ofReal hn.le)))

/-- The deterministic part: all rays shrink, so only finitely many cells are large. -/
theorem mesh_of (hG : Geo Φ z) (hN : ∀ a, ∀ ε > 0,
    {b | Negative Φ z a b ∧ ENNReal.ofReal ε ≤ ediam (Φ.viewFrom z a b '' closedBall 0 1)}.Finite) :
    ∀ ε > 0, {a | ε ≤ diam (Φ.view z a '' closedBall 0 1)}.Finite := by
  have hnest := cell_nested Φ z fun a i => (hG.chart a i).closed
  have hnull : S07.NestedNullTree (cell Φ z) := by
    refine nullTree_of_rays Φ z hnest (fun a ε hε => cell_children_finite Φ z hG.chart (fun a ε hε => ?_) a hε)
      (fun ε hε => positive_finite hG hε) fun β hβ => ?_
    · refine ((P485.step_large (hG.step a) ε hε).preimage (hG.inj a).injOn).subset fun i hi => ⟨hG.some a i, ?_⟩
      have hb : Bornology.IsBounded (T.map (Φ.node z a) (num Φ z a i) '' closedBall 0 1) :=
        isBounded_closedBall.subset (hG.chart a i).closed.image_subset
      exact (ENNReal.ofReal_le_iff_le_toReal hb.ediam_ne_top).1 hi
    · obtain ⟨N, hN'⟩ := eventually_atTop.1 hβ
      change Tendsto (fun n => ediam (cell Φ z (P157.pre β n))) atTop (𝓝 0)
      have hanti : Antitone fun n => cell Φ z (P157.pre β n) :=
        antitone_nat_of_succ_le fun n => by rw [P157.pre_succ]; exact hnest _ _
      rw [ENNReal.tendsto_nhds_zero]
      by_contra hcon
      push Not at hcon
      obtain ⟨e, he, hf⟩ := hcon
      obtain ⟨x, hx0, hx⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 he
      have hx' : (0 : ℝ) < x := by exact_mod_cast hx0
      have hbig : ∀ n, ENNReal.ofReal x ≤ ediam (cell Φ z (P157.pre β n)) := fun n => by
        obtain ⟨m, hm, h1⟩ := (hf.forall_exists_of_atTop n)
        rw [ENNReal.ofReal_coe_nnreal]
        exact hx.le.trans (h1.le.trans (ediam_mono (hanti hm)))
      have hinj : ∀ r : ℕ → ℕ, Function.Injective (P157.pre r) := fun r a b e => by
        rw [← P157.pre_length r a, e, P157.pre_length]
      obtain ⟨δ, hδ, hd⟩ := P485.small_image (viewFrom_chart Φ z hG.chart [] (P157.pre β N)).cont hx'
      refine (hN (P157.pre β N) δ hδ).not_infinite ((infinite_range_of_injective (hinj fun i => β (N + i))).mono ?_)
      rintro _ ⟨n, rfl⟩
      have h1 := hbig (N + n)
      rw [cell, FanSpace.view, P157.pre_add, viewFrom_append, image_comp] at h1
      refine ⟨fun c h0 hc => ?_, hd _ (viewFrom_chart Φ z hG.chart _ _).closed.image_subset h1⟩
      have hc' : c = P157.pre (fun i => β (N + i)) c.length := by
        refine (List.prefix_iff_eq_take.1 hc).trans ?_
        have hl : c.length ≤ n := by simpa [P157.pre_length] using hc.length_le
        apply List.ext_getElem
        · simp [P157.pre, hl]
        · intro i h1 h2; simp [P157.pre]
      rw [hc', ← P157.pre_add]
      exact hN' _ (Nat.le_add_right _ _)
  exact fun ε hε => finite_diam_of_nullTree Φ z hnull hε

/-- What holds at almost every sample of the tree. -/
theorem good_ae (h1 : S04.L4_4_joint) (h2 : S04.L4_4_limit) (h9 : S06.L4_9) (hT : IsDiskTree T)
    (hH : ∀ᵐ d ∂diskLaw 2 1, ImageBound 2 d.1 boundaryCircle (H d)) : ∀ᵐ ω ∂T.law, Good T H ω := by
  have i1 : IsProbabilityMeasure T.law := hT.1
  have mD : Measurable fun ω => (T.disk ω).1 := measurable_fst.comp hT.2.1
  have eD : T.law.map (fun ω => (T.disk ω).1) = S05.K 2 1 := by
    have e : T.law.map (fun ω => (T.disk ω).1) = (T.law.map T.disk).map Prod.fst := (Measure.map_map measurable_fst hT.2.1).symm
    rw [e, hT.2.2.2.2.2.1, unitLaw, Measure.map_fst_prod, measure_univ, one_smul]
  have b1 : ∀ᵐ ω ∂T.law, ImageBound 2 (T.disk ω).1.1.1 boundaryCircle (H (T.disk ω).1.1) := by
    have := P485.fst_K.ae hH
    rw [← eD] at this
    exact ae_of_ae_map mD.aemeasurable this
  have b2 : ∀ᵐ ω ∂T.law, InteriorMetric (points dWin) (px T ω) ∧
      ∀ n : ℕ, 0 < lowerCost (points dWin) (px T ω) (1 / ((n : ℝ) + 1) / 2) := by
    have := ae_all_iff.2 fun n : ℕ => P157.root_low h1 h2 h9 one_pos (ε := 1 / ((n : ℝ) + 1) / 2) (by positivity)
    rw [← eD] at this
    filter_upwards [ae_of_ae_map mD.aemeasurable this] with ω hω
    exact ⟨(hω 0).1, fun n => (hω n).2⟩
  have b3 : ∀ᵐ ω ∂T.law, ∀ n, 0 < S07.jumpSize (T.path ω) n → ∀ q : InteriorPath (points dWin),
      length (unitProxy 2 (S08.scaleDisk (S07.jumpSize (T.path ω) n ^ 2) (T.disk (T.shift n ω)).1.1).1) q.1 0 1 ≤
        ENNReal.ofReal (S07.jumpSize (T.path ω) n ^ xi0) * length (px T (T.shift n ω)) q.1 0 1 := by
    refine ae_all_iff.2 fun n => ?_
    have mn : Measurable fun ω => (T.disk (T.shift n ω)).1 := mD.comp (hT.2.2.2.1 n)
    have en : T.law.map (fun ω => (T.disk (T.shift n ω)).1) = S05.K 2 1 := by
      have := (Measure.map_map mD (hT.2.2.2.1 n) (μ := T.law)).symm
      rw [shift_law hT n, eD] at this
      exact this
    exact P485.scale_ae h1 h2 mn en (P485.measurable_per hT n)
  filter_upwards [P485.ae_sh hT hT.2.2.2.2.2.2.2, b1, b2, b3, P913.nodeGood_ae hT] with ω c1 c2 c3 c4 c5
  exact ⟨⟨c1 [], fun _ _ hc => (P485.piece_geometry (c1 []) hc).2.2.2.2.2, c4, c2⟩, c5, fun n => (c1 [n]).1, c3.1, c3.2⟩

/-- **T3, p. 110.** -/
theorem FanMesh_of (h1 : CriticalFK.S04.L4_4_joint) (h2 : CriticalFK.S04.L4_4_limit) (h3 : CriticalFK.S06.L4_9)
    (h4 : CriticalFK.S06.U4_7_whole) (h5 : CriticalFK.S48.FanPowers) : CriticalFK.S48.FanMesh := by
  obtain ⟨p, hp1, -, hP⟩ := h5
  have hp : 0 < p := one_pos.trans hp1
  have hx : 0 < xi0 := gamma0_spec.2.2.1
  obtain ⟨γ₀, hγ₀, C, -, H, mH, hH⟩ := h4 (p / xi0) (div_pos hp hx)
  obtain ⟨a1, a2⟩ := hH 2 ⟨hγ₀.2, le_rfl⟩ 1 one_pos
  intro Ω Z _ _ T Φ hF
  have m2 : Measurable fun x : DiskState => H 2 x ^ (p / xi0) := (mH 2).pow_const _
  have hg : ∫⁻ y, H 2 y.1.1 ^ (p / xi0) ∂unitLaw ≠ ⊤ := by
    have m1 : Measurable fun x : S05.D => H 2 x.1 ^ (p / xi0) := m2.comp measurable_fst
    have e0 : unitLaw.map Prod.fst = S05.K 2 1 := by rw [unitLaw, Measure.map_fst_prod, measure_univ, one_smul]
    have e1 := lintegral_map (μ := unitLaw) m1 measurable_fst
    rw [e0] at e1
    have e2 := lintegral_map (μ := S05.K 2 1) m2 measurable_fst
    rw [show (S05.K 2 1).map Prod.fst = diskLaw 2 1 from (P131.data_of h1 h2 (Or.inr rfl) one_pos).root_fst] at e2
    rw [← e1, ← e2]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top a2
  have hgood : ∀ᵐ z ∂Φ.law, ∀ a, Good T (H 2) (Φ.node z a) := ae_all_iff.2 fun a =>
    ae_of_ae_map (hF.2.2.2.2.1 a).aemeasurable ((P660.node_law hF a).ae_le (good_ae h1 h2 h3 hF.1 a1))
  filter_upwards [hgood, hF.2.2.2.2.2.2.2.1,
    hP Ω Z T Φ hF (fun y => H 2 y.1.1 ^ (p / xi0)) (m2.comp measurable_fst.fst) hg] with z c1 c2 c3
  have hG := geo_of c1 c2
  exact mesh_of hG fun a ε hε => negative_finite c1 hG hp a (c3 a) hε

end CriticalFK.P654

#print axioms CriticalFK.P654.FanMesh_of
