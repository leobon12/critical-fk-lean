import CriticalFK.P484LengthMeas
import CriticalFK.P99Critical
import CriticalFK.P65Observables

/-! Lengths for `S48.LengthAgreement`: a constant added to the field, and two charts of one domain of the sphere
(the proof of `P189.cut_automorphism`, without the data of the closure). -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P487
open S04 S08 S09 P484

theorem chart_shift (u : S04.DiskField) (c : ℝ) :
    diskChartBoundary 2 (shift u c) = ENNReal.ofReal (Real.exp c) • diskChartBoundary 2 u := by
  unfold diskChartBoundary
  rw [P65.chg_shift 2 P189.conf_cayley]
  simp only [halfLength, boundaryInitial, ite_true]
  rw [P99.critical_shift, smul_comm, Measure.map_smul _ (by unfold S04.cayley; fun_prop)]

theorem rec_shift (g : DiskAut) (u : S04.DiskField) (c : ℝ) :
    reconstructedBoundary 2 g (shift u c) = ENNReal.ofReal (Real.exp c) • reconstructedBoundary 2 g u := by
  unfold reconstructedBoundary autField
  rw [P65.chg_shift 2 (P88.conf_aut g), chart_shift, Measure.map_smul _ (P88.measurable_autMap g).aemeasurable]

theorem good_shift {u : S04.DiskField} (h : u ∈ intrinsicGood 2) (c : ℝ) :
    shift u c ∈ intrinsicGood 2 ∧
      intrinsicDiskBoundary 2 (shift u c) = ENNReal.ofReal (Real.exp c) • intrinsicDiskBoundary 2 u := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := P88.intrinsic_to le_rfl h
  have h2' : ∀ᵐ g ∂automorphismLaw, diskChartBoundary 2 (autField 2 g u) univ < ⊤ := h2
  have h4 : ∀ᵐ g ∂automorphismLaw, reconstructedBoundary 2 g (shift u c) =
      ENNReal.ofReal (Real.exp c) • intrinsicDiskBoundary 2 u := by
    filter_upwards [P88.ae_reading h1.1, h2'] with g a1 a2
    rw [rec_shift, ← P88.reading_raw a2, a1, h3]
  obtain ⟨h5, h6⟩ := P88.value_eq h4
  have := h.2.1
  refine ⟨⟨h5, ?_, ?_⟩, h6⟩
  · rw [h6]
    exact ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  · rw [h6, Measure.smul_apply, h.2.2, smul_zero]

theorem mass_shift (u : S04.DiskField) (c : ℝ) : mass (shift u c) = Real.exp c * mass u := by
  by_cases h : u ∈ intrinsicGood 2
  · obtain ⟨h1, h2⟩ := good_shift h c
    rw [mass_good h1, mass_good h, h2, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_pos c).le]
  · rw [mass_bad h, mul_zero, mass_bad]
    intro h1
    have h2 := (good_shift h1 (-c)).1
    have e : shift (shift u c) (-c) = u :=
      Lib.N25_2.fld_ext fun φ => by rw [S03F1.shift_eval, S03F1.shift_eval]; ring
    exact h (e ▸ h2)

/-- The field of the sphere in the chart `M`. -/
abbrev fieldAt (s : ST2.State) (M : ST3.Sphere ≃ₜ ST3.Sphere) : Fld ⊤ :=
  ST2.localField (ST2.QGamma 2) (ST2.recoordinate (ST2.QGamma 2) s.1 M)

theorem conf_top {φ : ℂ → ℂ} (hd : DifferentiableOn ℂ φ (Metric.ball 0 1)) (hi : InjOn φ (Metric.ball 0 1)) :
    Conf φ dWin ⊤ := ⟨by rwa [P189.points_disk], by rwa [P189.points_disk], fun _ _ => trivial⟩

/-- Two charts of one domain differ by an automorphism of the disk. -/
theorem chart_automorphism (s : ST2.State) {M M' : ST3.Sphere ≃ₜ ST3.Sphere} {φ φ' : ℂ → ℂ}
    (hM : ST2.IsMobius M) (hd : DifferentiableOn ℂ φ (Metric.ball 0 1)) (hi : InjOn φ (Metric.ball 0 1))
    (hM' : ST2.IsMobius M') (hd' : DifferentiableOn ℂ φ' (Metric.ball 0 1)) (hi' : InjOn φ' (Metric.ball 0 1))
    (him : (fun z => M (OnePoint.some (φ z))) '' Metric.ball 0 1 =
      (fun z => M' (OnePoint.some (φ' z))) '' Metric.ball 0 1) :
    ∃ a : DiskAut, chg 2 dWin φ (fieldAt s M) = autField 2 a (chg 2 dWin φ' (fieldAt s M')) := by
  have cφ := conf_top hd hi
  have cφ' := conf_top hd' hi'
  set LF := fieldAt s M with hLF
  set LF' := fieldAt s M' with hLF'
  let N : ST2.Sphere ≃ₜ ST2.Sphere := M.trans M'.symm
  have hN : ST2.IsMobius N := P46.isMobius_trans _ _ (P46.isMobius_symm _ hM') hM
  have hNM : N.trans M' = M := by ext z; simp [N]
  let ψ := P46.planeMap N
  have key : ∀ w ∈ Metric.ball (0:ℂ) 1, ∃ w' ∈ Metric.ball (0:ℂ) 1, N (pt (φ w)) = pt (φ' w') := fun w hw => by
    have h1 : M (OnePoint.some (φ w)) ∈ (fun z => M' (OnePoint.some (φ' z))) '' Metric.ball 0 1 := him ▸ ⟨w, hw, rfl⟩
    obtain ⟨w', hw', e1⟩ := h1
    refine ⟨w', hw', ?_⟩
    change M'.symm (M (OnePoint.some (φ w))) = _
    rw [← e1]; exact M'.symm_apply_apply _
  have key' : ∀ w' ∈ Metric.ball (0:ℂ) 1, ∃ w ∈ Metric.ball (0:ℂ) 1, N (pt (φ w)) = pt (φ' w') := fun w' hw' => by
    have h1 : M' (OnePoint.some (φ' w')) ∈ (fun z => M (OnePoint.some (φ z))) '' Metric.ball 0 1 := him.symm ▸ ⟨w', hw', rfl⟩
    obtain ⟨w, hw, e1⟩ := h1
    refine ⟨w, hw, ?_⟩
    change M'.symm (M (OnePoint.some (φ w))) = _
    rw [show M (OnePoint.some (φ w)) = M' (OnePoint.some (φ' w')) from e1]; exact M'.symm_apply_apply _
  have hψ : ∀ {w w' : ℂ}, N (pt (φ w)) = pt (φ' w') → ψ (φ w) = φ' w' := fun {w w'} h0 => by
    change P48.finiteCoordinate (N (pt (φ w))) = _
    rw [h0]; rfl
  let W : Window := ⟨φ '' Metric.ball 0 1, P189.image_open hd hi⟩
  have cφW : Conf φ dWin W := ⟨cφ.diff, cφ.inj, fun z hz => ⟨z, by rwa [P189.points_disk] at hz, rfl⟩⟩
  have cψ : Conf ψ W ⊤ := P46.planeMap_conf N hN fun z hz => by
    obtain ⟨w, hw, rfl⟩ := hz
    obtain ⟨w', -, e1⟩ := key w hw
    exact ⟨φ' w', trivial, e1.symm⟩
  have step : restrictField W LF = chg 2 W ψ LF' := by
    have h1 := P65.recoordinate_chg 2 (ST2.recoordinate (ST2.QGamma 2) s.1 M') N hN (U := ⊤) (V := W) cψ
      fun z hz => by
        obtain ⟨w, hw, rfl⟩ := hz
        obtain ⟨w', -, e1⟩ := key w hw
        rw [e1]; exact congrArg pt (hψ e1).symm
    rwa [P65.recoordinate_comp 2 _ M' N hM' hN, hNM, Lib.N21_2.restrictField_self] at h1
  let g : ℂ → ℂ := fun w => Function.invFunOn φ' (Metric.ball 0 1) (ψ (φ w))
  have hg : ∀ w ∈ Metric.ball (0:ℂ) 1, g w ∈ Metric.ball (0:ℂ) 1 ∧ φ' (g w) = ψ (φ w) := fun w hw => by
    obtain ⟨w', hw', e1⟩ := key w hw
    have h1 : ψ (φ w) ∈ φ' '' Metric.ball 0 1 := ⟨w', hw', (hψ e1).symm⟩
    exact ⟨Function.invFunOn_mem h1, Function.invFunOn_eq h1⟩
  have hgi : InjOn g (Metric.ball 0 1) := fun w hw z hz h0 => by
    have h1 : ψ (φ w) = ψ (φ z) := by rw [← (hg w hw).2, ← (hg z hz).2, h0]
    exact hi hw hz (cψ.inj ⟨w, hw, rfl⟩ ⟨z, hz, rfl⟩ h1)
  have hgs : SurjOn g (Metric.ball 0 1) (Metric.ball 0 1) := fun w' hw' => by
    obtain ⟨w, hw, e1⟩ := key' w' hw'
    refine ⟨w, hw, hi' (hg w hw).1 hw' ?_⟩
    rw [(hg w hw).2, hψ e1]
  have hgd : DifferentiableOn ℂ g (Metric.ball 0 1) := by
    refine (Lib.N79_1Ring.differentiableOn_invFunOn Metric.isOpen_ball hd' hi').comp
      (cψ.diff.comp hd fun w hw => ⟨w, hw, rfl⟩) fun w hw => ?_
    obtain ⟨w', hw', e1⟩ := key w hw
    exact ⟨w', hw', (hψ e1).symm⟩
  have hgb : BijOn g (Metric.ball 0 1) (Metric.ball 0 1) := ⟨fun w hw => (hg w hw).1, hgi, hgs⟩
  obtain ⟨a, ha, ha0⟩ := hgs (Metric.mem_ball_self one_pos)
  obtain ⟨l, hl, hgl⟩ := Lib.N36_3.disk_automorphism hgd hgb ha ha0
  refine ⟨⟨(a, l), mem_ball_zero_iff.1 ha, hl⟩, ?_⟩
  have cg : Conf g dWin dWin := by
    rw [← P189.points_disk] at hgd hgi
    exact ⟨hgd, hgi, by rw [P189.points_disk]; exact hgb.mapsTo⟩
  rw [← P189.chg_rest (le_top : W ≤ ⊤) cφW, step, chg_comp 2 cψ cφW]
  have e1 : chg 2 dWin (ψ ∘ φ) LF' = chg 2 dWin (φ' ∘ g) LF' :=
    S03S2.chg_congr' 2 (fun w hw => ((hg w (by rwa [P189.points_disk] at hw)).2).symm) _
  rw [e1, ← chg_comp 2 cφ' cg]
  refine S03S2.chg_congr' 2 (fun w hw => ?_) _
  rw [hgl w (by rwa [P189.points_disk] at hw)]
  exact (mul_div_assoc _ _ _).symm

/-- The mass of the field of the sphere in a domain does not depend on the chart. -/
theorem mass_chart (s : ST2.State) {M M' : ST3.Sphere ≃ₜ ST3.Sphere} {φ φ' : ℂ → ℂ}
    (hM : ST2.IsMobius M) (hd : DifferentiableOn ℂ φ (Metric.ball 0 1)) (hi : InjOn φ (Metric.ball 0 1))
    (hM' : ST2.IsMobius M') (hd' : DifferentiableOn ℂ φ' (Metric.ball 0 1)) (hi' : InjOn φ' (Metric.ball 0 1))
    (him : (fun z => M (OnePoint.some (φ z))) '' Metric.ball 0 1 =
      (fun z => M' (OnePoint.some (φ' z))) '' Metric.ball 0 1) :
    mass (chg 2 dWin φ (fieldAt s M)) = mass (chg 2 dWin φ' (fieldAt s M')) := by
  obtain ⟨a, ha⟩ := chart_automorphism s hM hd hi hM' hd' hi' him
  rw [ha, mass_aut]

/-- A proper pair shows both sides of the loop in charts, and its length is the mass there. -/
theorem pair_side {s : ST2.State} {η : ST3.Loop} {b : Bool} {p : QuantumPair} {e : Bool → SphereClosureMap}
    (h : ActualPair 2 (s, η, b) p e) (g : ProperPair p) (sd : Bool) :
    ∃ (M : ST3.Sphere ≃ₜ ST3.Sphere) (φ : ℂ → ℂ), ST2.IsMobius M ∧ DifferentiableOn ℂ φ (Metric.ball 0 1) ∧
      InjOn φ (Metric.ball 0 1) ∧ (fun z => M (OnePoint.some (φ z))) '' Metric.ball 0 1 = sideDomain η sd ∧
      mass (chg 2 dWin φ (fieldAt s M)) = p.1.1 := by
  obtain ⟨a1, -, -, -, -, a2, a3, -, -, a4, a5, -⟩ := h
  have key : ∀ {c : Bool} {d : DiskState} {e : SphereClosureMap}, InteriorCut 2 (s, η, b) c d e → GoodReading d.1 →
      CircleLength d.2.2 p.1.1 → ∃ (M : ST3.Sphere ≃ₜ ST3.Sphere) (φ : ℂ → ℂ), ST2.IsMobius M ∧
      DifferentiableOn ℂ φ (Metric.ball 0 1) ∧
      InjOn φ (Metric.ball 0 1) ∧ (fun z => M (OnePoint.some (φ z))) '' Metric.ball 0 1 = sideDomain η c ∧
      mass (chg 2 dWin φ (fieldAt s M)) = p.1.1 := by
    rintro c d e ⟨M, φ, b1, b2, b3, b4, -, b5, b6, -⟩ g1 g2
    refine ⟨M, φ, b1, b2, b3, b4, ?_⟩
    have h1 : unitChart d.1 = chg 2 dWin φ (fieldAt s M) := by
      rw [b5]; exact P189.unitChart_chg (conf_top b2 b3) _
    rw [← h1, mass_good g1.1, g1.2, P189.chart_mass a1 (by rw [← b6]; exact g2), ENNReal.toReal_ofReal a1.le]
  cases b <;> cases sd
  · exact key a2 g.1 a4
  · exact key a3 g.2 a5
  · exact key a3 g.2 a5
  · exact key a2 g.1 a4

end CriticalFK.P487
