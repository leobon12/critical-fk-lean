import CriticalFK.P112Regular
import CriticalFK.P103Run
import CriticalFK.P101Chart
import InteractingSLE.Foundations.Complex.Kernel

/-! P112: the parent trace of a disk with two different marks, the target component,
and genuine charts of the components. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal ComplexOrder Classical
namespace CriticalFK.P112
open CriticalFK.S05

/-! ### Every component has its selected chart -/

theorem exists_probe {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty) : ∃ n, rationalPoint n ∈ U := by
  have hd : DenseRange (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  have hc : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by fun_prop
  obtain ⟨z, hz⟩ := hne
  obtain ⟨q, hq⟩ := hd.exists_mem_open (hU.preimage hc) ⟨(z.re, z.im), by
    simpa [Complex.re_add_im] using hz⟩
  refine ⟨Encodable.encode q, ?_⟩
  simp only [rationalPoint, Encodable.encodek, Option.getD_some]
  exact hq

theorem simply (η : C(unitInterval, ℂ)) (h0 : ‖η 0‖ = 1) {U : Set ℂ}
    (hU : IsComp (IGBlueprint.D \ range η) U) : IsSimplyConnected U := by
  have hw : IsConnected (P103.wall η) := by
    refine ⟨⟨η 0, Or.inl (mem_sphere_zero_iff_norm.2 h0)⟩, ?_⟩
    exact IsPreconnected.union (η 0) (mem_sphere_zero_iff_norm.2 h0) ⟨0, rfl⟩
      (isPreconnected_sphere (by simp) _ _) (isPreconnected_range η.continuous)
  have h := Lib.SphereRiemann.isSimplyConnected_preimage_pt'
    ((P103.wall_compact η).image P103.pt_emb.continuous).isClosed
    (hw.image _ P103.pt_emb.continuous.continuousOn) (P103.comp_sphere η hU)
    (by rintro ⟨z, -, hz⟩; exact OnePoint.coe_ne_infty z hz)
  rw [preimage_image_eq _ P103.pt_emb.injective] at h
  exact h.2.2

/-- **The selected chart is genuine**, and closed. -/
theorem comp_chart (η : C(unitInterval, ℂ)) (h0 : ‖η 0‖ = 1) {U : Set ℂ}
    (hU : IsComp (IGBlueprint.D \ range η) U) : Cht U (componentChart U) := by
  obtain ⟨hUo, hUc, hUs⟩ := P103.comp_facts (isCompact_range η.continuous) hU
  have hp : rationalPoint (firstProbe U) ∈ U := by
    have h := exists_probe hUo hUc.nonempty
    unfold firstProbe
    rw [dite_eq_left h]
    exact Nat.find_spec h
  have hne : U ≠ univ := fun h => by
    have := hUs (h ▸ mem_univ (1 : ℂ))
    simp [IGBlueprint.D] at this
  obtain ⟨f, hf, hf0, hd⟩ :=
    InteractingSLE.exists_isConformalBijection_ball_onto hUo hUc (simply η h0 hU) hne hp
  have hex : ∃ f : ℂ → ℂ, IsComponentChart U f ∧ f 0 = rationalPoint (firstProbe U) ∧
      (deriv f 0).im = 0 ∧ 0 < (deriv f 0).re :=
    ⟨f, ⟨hf.1, hf.2⟩, hf0, (Complex.pos_iff.1 hd).2.symm, (Complex.pos_iff.1 hd).1⟩
  have e : componentChart U = radialExtension hex.choose := dite_eq_left hex
  rw [e]
  have hc := hex.choose_spec.1
  obtain ⟨k1, k2⟩ := P103.chart_closure η hU hc
  exact cht_of hc k1 k2

/-! ### The trace -/

/-- The marks are different points of the circle. -/
def Marks (d : MarkedD) : Prop :=
  d.1.2 ∈ S04.boundaryCircle ∧ d.2 ∈ S04.boundaryCircle ∧ d.1.2 ≠ d.2

variable {d : MarkedD} {g : Geometry}

theorem trace_eq (hd : Marks d) (hg : P103.Tame g) (s : ℝ≥0) :
    parentTrace d g s = P110.Mo d.1.2 (P101.mid d.1.2 d.2) (g.full s) := by
  have := P101.unitChart_eq hd.1 hd.2.1 hd.2.2 (hg.2 s)
  unfold unitParentChart at this
  rwa [ite_eq_right (P101.cayley_ne_one _), P101.uncayley_cayley (hg.2 s)] at this

theorem trace_zero (hd : Marks d) (hg : P103.Tame g) (h0 : g.full 0 = 0) : ‖parentTrace d g 0‖ = 1 := by
  rw [trace_eq hd hg]
  exact P110.mo_real hd.1 (P101.mid_norm _ _) (P101.mid_im hd.1 hd.2.1 hd.2.2) (by rw [h0]; simp)

theorem trace_ne (hd : Marks d) (hg : P103.Tame g) (s : ℝ≥0) : parentTrace d g s ≠ d.2 := by
  rw [trace_eq hd hg]
  have := P110.mo_ne hd.1 (P101.mid_norm d.1.2 d.2) (P101.mid_im hd.1 hd.2.1 hd.2.2) (hg.2 s)
  rwa [P101.mid_sq hd.1 hd.2.1] at this

/-- The target component exists at every time. -/
theorem target_spec (hd : Marks d) (hg : P103.Tame g) (s : ℝ≥0) :
    IsTargetComponent d g s (targetComponent d g s) := by
  have hK : IsCompact (parentTrace d g '' Icc 0 s) :=
    isCompact_Icc.image (P103.parentTrace_continuous d hg)
  have h2 : ‖d.2‖ = 1 := hd.2.1
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl d.2 (by
    rintro ⟨t, -, ht⟩; exact trace_ne hd hg t ht)
  set S : Set ℂ := (fun r : ℝ => (r : ℂ) * d.2) '' Ioo (max 0 (1 - ε)) 1 with hS
  have hSc : IsPreconnected S := isPreconnected_Ioo.image _ (by fun_prop)
  have hSs : S ⊆ complementAt d g s := by
    rintro _ ⟨r, hr, rfl⟩
    have h3 := (le_max_left _ _).trans_lt hr.1
    have h4 := (le_max_right _ _).trans_lt hr.1
    refine ⟨mem_ball_zero_iff.2 ?_, hb (mem_ball_iff_norm.2 ?_)⟩
    · rw [norm_mul, h2, mul_one, Complex.norm_real, Real.norm_of_nonneg h3.le]; exact hr.2
    · have : (r : ℂ) * d.2 - d.2 = ((r - 1 : ℝ) : ℂ) * d.2 := by push_cast; ring
      rw [this, norm_mul, h2, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith [hr.2])]
      linarith
  obtain ⟨r, hr⟩ := exists_between (show max 0 (1 - ε) < 1 from max_lt one_pos (by linarith))
  have hr' : (r : ℂ) * d.2 ∈ S := ⟨r, hr, rfl⟩
  have hW : IsTargetComponent d g s (connectedComponentIn (complementAt d g s) ((r : ℂ) * d.2)) :=
    ⟨⟨_, hSs hr', rfl⟩, ε, hε, fun r' h' => hSc.subset_connectedComponentIn hr' hSs ⟨r', h', rfl⟩⟩
  have hex : ∃! U, IsTargetComponent d g s U := ⟨_, hW, fun U hU => P103.target_unique hU hW⟩
  have he : targetComponent d g s = hex.exists.choose := dite_eq_left hex
  rw [he]
  exact hex.exists.choose_spec

/-- **The birth of a component is a cut.** -/
theorem birth_cut (hd : Marks d) (hg : P103.Tame g) (h0 : g.full 0 = 0) {q : ℂ}
    (hqD : q ∈ IGBlueprint.D) (hq : q ∈ bornRegion d g q)
    (hne : bornRegion d g q ≠ targetComponent d g (birthTime d g q).toNNReal) :
    Cut (parentTrace d g) (birthTime d g q).toNNReal (bornRegion d g q)
      (targetComponent d g (birthTime d g q).toNNReal) := by
  set σ := (birthTime d g q).toNNReal with hσ
  have hU : IsComp (IGBlueprint.D \ parentTrace d g '' Icc 0 σ) (bornRegion d g q) :=
    ⟨q, connectedComponentIn_subset _ _ hq, rfl⟩
  have hT := (target_spec hd hg σ).1
  have h00 := trace_zero hd hg h0
  refine ⟨P103.parentTrace_continuous d hg, h00, ?_, hU, hT, hne, fun s hs => ?_⟩
  · refine pos_iff_ne_zero.2 fun k => hne ?_
    have hDs : IGBlueprint.D ⊆ IGBlueprint.D \ parentTrace d g '' Icc 0 σ := by
      rintro z hz
      refine ⟨hz, ?_⟩
      rintro ⟨t, ht, rfl⟩
      rw [k] at ht
      rw [show t = 0 from le_antisymm ht.2 ht.1] at hz
      exact absurd h00 (mem_ball_zero_iff.1 hz).ne
    obtain ⟨t, ht⟩ := comp_ne hT
    exact comp_eq hU hT hq (comp_max hT (convex_ball (0 : ℂ) 1).isPreconnected hDs (comp_sub hT ht).1 ht hqD)
  · have hqs : q ∈ targetComponent d g s := by
      by_contra k
      have h1 : birthTime d g q ≤ s := iInf_le_of_le ⟨s, k⟩ le_rfl
      have h2 : σ ≤ s := by simpa using ENNReal.toNNReal_mono ENNReal.coe_ne_top h1
      exact absurd h2 (not_le.2 hs)
    have hV := (target_spec hd hg s).1
    refine ⟨_, hV, comp_max hV (comp_conn hU) ((comp_sub hU).trans ?_) hq hqs, P103.target_antitone d g hs.le⟩
    exact sdiff_subset_sdiff_right (image_mono (Icc_subset_Icc_right hs.le))

/-- **The pinch access**, for every pair of marks and every tame branch from the origin. -/
theorem pinch_run {γ : ℝ} (hd : Marks d) (hg : P103.Tame g) (h0 : g.full 0 = 0) {n : ℕ} {c : PinchDisk S05.D}
    (h : rawCut γ d g n = some c) :
    (𝓝[incomingTimes d g c] c.time).NeBot ∧
      Tendsto (fun s => primePreimage c.chart (parentTrace d g s))
        (𝓝[incomingTimes d g c] c.time) (𝓝 (incomingPrime d g c)) ∧
      incomingPrime d g c ∈ S04.boundaryCircle ∧
      c.chart (incomingPrime d g c) = c.root := by
  have hc : (rationalPoint n ∈ IGBlueprint.D ∧ rationalPoint n ∈ bornRegion d g (rationalPoint n) ∧
      bornRegion d g (rationalPoint n) ≠
        targetComponent d g (birthTime d g (rationalPoint n)).toNNReal) ∧
      c.chart = componentChart (bornRegion d g (rationalPoint n)) ∧
      c.time = (birthTime d g (rationalPoint n)).toNNReal ∧
      c.root = parentTrace d g (birthTime d g (rationalPoint n)).toNNReal := by
    unfold rawCut at h
    dsimp only at h
    split_ifs at h with h2
    all_goals
      refine ⟨⟨h2.1, h2.2.2.1, h2.2.2.2.2⟩, ?_⟩
      rw [← Option.some.inj h]
      exact ⟨rfl, rfl, rfl⟩
  obtain ⟨⟨h1, h2, h3⟩, e1, e2, e3⟩ := hc
  have cut := birth_cut hd hg h0 h1 h2 h3
  set σ := (birthTime d g (rationalPoint n)).toNNReal
  set U := bornRegion d g (rationalPoint n)
  have hF : Cht U (componentChart U) := by
    refine comp_chart (P103.pathTo d hg σ) ?_ (by rw [P103.range_pathTo]; exact cut.hU)
    show ‖parentTrace d g (0 * σ)‖ = 1
    rw [zero_mul]; exact trace_zero hd hg h0
  obtain ⟨k1, p, hp, hp', k2⟩ := pinch cut hF (I := incomingTimes d g c) fun s => by
    rw [← e1, ← e2, ← show c.root = parentTrace d g c.time by rw [e3, e2]]
    exact Iff.rfl
  rw [← e2, ← e1] at k2
  rw [← e2] at k1
  have hlim : incomingPrime d g c = p := k2.limUnder_eq
  rw [hlim]
  exact ⟨k1, k2, hp, by rw [e1, hp', e3]⟩

end CriticalFK.P112
