import CriticalFK.S09StatementsSampling
import CriticalFK.S04Statements5
import CriticalFK.P65Coordinates
import CriticalFK.P46PlanarCharts
import CriticalFK.P88Aut
import MoT.S03J2C
import MoT.S08LA
import MoT.S06O2R
import MoT.S06P1BO4s
import IGBlueprint.Lib.N79_1RingUnique
import IGBlueprint.Lib.N36_3Change

/-! P189: the length of a cut loop does not depend on the chart. Two cuts of the same side of the
same loop differ by an automorphism of the disk; the intrinsic boundary measure is equivariant. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P189
open S04 S08 S09

theorem points_disk : points dWin = Metric.ball (0 : ℂ) 1 := IGBlueprint.Lib.N21_1Pair.points_diskWin

theorem conf_uncayley : Conf uncayley dWin hWin := MoT.S03J2.disk_cay.conf

theorem conf_cayley : Conf S04.cayley hWin dWin where
  diff z hz := by
    have h0 : z + Complex.I ≠ 0 := QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (le_of_lt hz)
    have h1 : DifferentiableAt ℂ (fun z : ℂ => z - Complex.I) z := by fun_prop
    have h2 : DifferentiableAt ℂ (fun z : ℂ => z + Complex.I) z := by fun_prop
    exact (h1.div h2 h0).differentiableWithinAt
  inj z hz w hw h := by
    have e : ∀ {z : ℂ}, z ∈ points hWin → uncayley (S04.cayley z) = z := fun {z} hz =>
      QuantumZipper.CA.cayleyInv_cayley (QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (le_of_lt hz))
    rw [← e hz, ← e hw, h]
  maps z hz := by rw [points_disk]; exact QuantumZipper.CA.cayley_mem_ball hz

theorem disk_ne_one {w : ℂ} (hw : w ∈ points dWin) : w ≠ 1 := fun h => by
  rw [points_disk, h, mem_ball_zero_iff, norm_one] at hw; exact lt_irrefl _ hw

theorem cayley_uncayley {w : ℂ} (hw : w ∈ points dWin) : S04.cayley (uncayley w) = w :=
  QuantumZipper.CA.cayley_cayleyInv (disk_ne_one hw)

theorem hWin_ne {z : ℂ} (hz : z ∈ points hWin) : z ≠ 0 := fun h => by
  have h1 : 0 < z.im := hz
  rw [h, Complex.zero_im] at h1; exact lt_irrefl _ h1

theorem conf_exp : Conf Complex.exp quantumStrip hWin := MoT.S06O2.conf_exp

theorem conf_log : Conf Complex.log hWin quantumStrip := MoT.S08L.conf_log

theorem conf_compactify : Conf S04.compactify quantumStrip dWin := conf_cayley.comp conf_exp

theorem conf_logUncayley : Conf (fun z => Complex.log (uncayley z)) dWin quantumStrip := conf_log.comp conf_uncayley

/-- The disk chart of a field pulled back to the strip through the compactification. -/
theorem unitChart_chg {U : Window} {φ : ℂ → ℂ} (hφ : Conf φ dWin U) (h : Fld U) :
    unitChart (chg 2 quantumStrip (fun z => φ (S04.compactify z)) h) = chg 2 dWin φ h := by
  unfold unitChart
  have e : chg 2 quantumStrip (fun z => φ (S04.compactify z)) h = chg 2 quantumStrip S04.compactify (chg 2 dWin φ h) :=
    (chg_comp 2 hφ conf_compactify h).symm
  rw [e, chg_comp 2 conf_compactify conf_logUncayley]
  refine (S03S2.chg_congr' 2 (g := id) (fun z hz => ?_) _).trans (chg_id 2 _)
  change S04.cayley (Complex.exp (Complex.log (uncayley z))) = z
  rw [Complex.exp_log (hWin_ne (conf_uncayley.maps hz)), cayley_uncayley hz]

/-- Restriction first does not change a pull back. -/
theorem chg_rest {U V W : Window} (hVU : V ≤ U) {φ : ℂ → ℂ} (hφ : Conf φ W V) (h : Fld U) :
    chg 2 W φ (restrictField V h) = chg 2 W φ h := by
  have hi : Conf id V U := ⟨differentiableOn_id, injOn_id _, fun _ hz => hVU hz⟩
  rw [← S06P1B.chg_id_restrict 2 hVU, chg_comp 2 hi hφ]; rfl

theorem image_open {φ : ℂ → ℂ} (hd : DifferentiableOn ℂ φ (Metric.ball 0 1)) (hi : InjOn φ (Metric.ball 0 1)) :
    IsOpen (φ '' Metric.ball 0 1) :=
  QuantumZipper.CA.isOpen_image_of_injOn Metric.isOpen_ball hd hi Metric.isOpen_ball Subset.rfl

/-- Two cuts of the same side differ by an automorphism of the disk. -/
theorem cut_automorphism {x : PalmPoint} {side : Bool} {d d' : DiskState} {e e' : SphereClosureMap}
    (h : InteriorCut 2 x side d e) (h' : InteriorCut 2 x side d' e') :
    ∃ a : DiskAut, unitChart d.1 = autField 2 a (unitChart d'.1) := by
  obtain ⟨M, φ, hM, hd, hi, him, -, hf, -⟩ := h
  obtain ⟨M', φ', hM', hd', hi', him', -, hf', -⟩ := h'
  have cφ : Conf φ dWin ⊤ := ⟨by rwa [points_disk], by rwa [points_disk], fun _ _ => trivial⟩
  have cφ' : Conf φ' dWin ⊤ := ⟨by rwa [points_disk], by rwa [points_disk], fun _ _ => trivial⟩
  rw [hf, hf', unitChart_chg cφ, unitChart_chg cφ']
  set LF := ST2.localField (ST2.QGamma 2) (ST2.recoordinate (ST2.QGamma 2) x.1.1 M) with hLF
  set LF' := ST2.localField (ST2.QGamma 2) (ST2.recoordinate (ST2.QGamma 2) x.1.1 M') with hLF'
  let N : ST2.Sphere ≃ₜ ST2.Sphere := M.trans M'.symm
  have hN : ST2.IsMobius N := P46.isMobius_trans _ _ (P46.isMobius_symm _ hM') hM
  have hNM : N.trans M' = M := by ext z; simp [N]
  let ψ := P46.planeMap N
  have key : ∀ w ∈ Metric.ball (0:ℂ) 1, ∃ w' ∈ Metric.ball (0:ℂ) 1, N (pt (φ w)) = pt (φ' w') := fun w hw => by
    have h1 : M (OnePoint.some (φ w)) ∈ sideDomain x.2.1 side := him ▸ ⟨w, hw, rfl⟩
    rw [← him'] at h1
    obtain ⟨w', hw', e1⟩ := h1
    refine ⟨w', hw', ?_⟩
    change M'.symm (M (OnePoint.some (φ w))) = _
    rw [← e1]; exact M'.symm_apply_apply _
  have key' : ∀ w' ∈ Metric.ball (0:ℂ) 1, ∃ w ∈ Metric.ball (0:ℂ) 1, N (pt (φ w)) = pt (φ' w') := fun w' hw' => by
    have h1 : M' (OnePoint.some (φ' w')) ∈ sideDomain x.2.1 side := him' ▸ ⟨w', hw', rfl⟩
    rw [← him] at h1
    obtain ⟨w, hw, e1⟩ := h1
    refine ⟨w, hw, ?_⟩
    change M'.symm (M (OnePoint.some (φ w))) = _
    rw [show M (OnePoint.some (φ w)) = M' (OnePoint.some (φ' w')) from e1]; exact M'.symm_apply_apply _
  have hψ : ∀ {w w' : ℂ}, N (pt (φ w)) = pt (φ' w') → ψ (φ w) = φ' w' := fun {w w'} h0 => by
    change P48.finiteCoordinate (N (pt (φ w))) = _
    rw [h0]; rfl
  let W : Window := ⟨φ '' Metric.ball 0 1, P189.image_open hd hi⟩
  have cφW : Conf φ dWin W := ⟨cφ.diff, cφ.inj, fun z hz => ⟨z, by rwa [points_disk] at hz, rfl⟩⟩
  have cψ : Conf ψ W ⊤ := P46.planeMap_conf N hN fun z hz => by
    obtain ⟨w, hw, rfl⟩ := hz
    obtain ⟨w', -, e1⟩ := key w hw
    exact ⟨φ' w', trivial, e1.symm⟩
  have step : restrictField W LF = chg 2 W ψ LF' := by
    have h1 := P65.recoordinate_chg 2 (ST2.recoordinate (ST2.QGamma 2) x.1.1 M') N hN (U := ⊤) (V := W) cψ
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
    rw [← points_disk] at hgd hgi
    exact ⟨hgd, hgi, by rw [points_disk]; exact hgb.mapsTo⟩
  rw [← chg_rest (le_top : W ≤ ⊤) cφW, step, chg_comp 2 cψ cφW]
  have e1 : chg 2 dWin (ψ ∘ φ) LF' = chg 2 dWin (φ' ∘ g) LF' :=
    S03S2.chg_congr' 2 (fun w hw => ((hg w (by rwa [points_disk] at hw)).2).symm) _
  rw [e1, ← chg_comp 2 cφ' cg]
  refine S03S2.chg_congr' 2 (fun w hw => ?_) _
  rw [hgl w (by rwa [points_disk] at hw)]
  exact (mul_div_assoc _ _ _).symm

theorem measurable_compactify : Measurable S04.compactify := by
  unfold S04.compactify S04.cayley; fun_prop

theorem measurable_stripBoundary : Measurable S04.stripBoundary := by
  unfold S04.stripBoundary
  refine Measurable.add (Complex.measurable_ofReal.comp (Real.measurable_log.comp measurable_norm)) ?_
  exact Measurable.ite measurableSet_Iio measurable_const measurable_const

/-- The mass of the boundary measure of a cut, read in the disk chart. -/
theorem chart_mass {h : StripField} {ℓ : ℝ} (hℓ : 0 < ℓ) (hc : CircleLength (diskState 2 h).2.2 ℓ) :
    diskChartBoundary 2 (unitChart h) univ = ENNReal.ofReal ℓ := by
  have h1 : (finiteVersion ((stripLength 2 h).map compactify) : Measure ℂ) univ = ENNReal.ofReal ℓ := hc.2.1
  have h2 : ((stripLength 2 h).map compactify) univ = ENNReal.ofReal ℓ := by
    by_cases hf : IsFiniteMeasure ((stripLength 2 h).map compactify)
    · rw [show finiteVersion ((stripLength 2 h).map compactify) = ⟨_, hf⟩ from dite_eq_left hf] at h1
      exact h1
    · rw [show finiteVersion ((stripLength 2 h).map compactify) = 0 from dite_eq_right hf] at h1
      refine absurd h1.symm (ne_of_gt ?_)
      change (0 : Measure ℂ) univ < _
      rw [Measure.coe_zero, Pi.zero_apply]; exact ENNReal.ofReal_pos.2 hℓ
  have ec : chg 2 hWin S04.cayley (unitChart h) = chg 2 hWin Complex.log h := by
    unfold unitChart
    rw [chg_comp 2 conf_logUncayley conf_cayley]
    refine S03S2.chg_congr' 2 (fun z hz => ?_) _
    exact congrArg Complex.log (QuantumZipper.CA.cayleyInv_cayley (QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (le_of_lt hz)))
  rw [← h2, Measure.map_apply measurable_compactify MeasurableSet.univ, preimage_univ]
  unfold diskChartBoundary
  rw [Measure.map_apply (by unfold S04.cayley; fun_prop) MeasurableSet.univ, preimage_univ, ec]
  simp only [halfLength, stripLength, stripLengthInitial, stripBoundaryCritical, boundaryInitial, ite_true, Measure.smul_apply]
  rw [Measure.map_apply measurable_stripBoundary MeasurableSet.univ, preimage_univ]

theorem measurable_autInv (g : DiskAut) : Measurable (autInv g) := by unfold autInv; fun_prop

/-- Two proper cuts of the same side have the same length. -/
theorem cut_length (h4 : CriticalFK.S04.U4_3_intrinsic_version) {x : PalmPoint} {side : Bool}
    {d d' : DiskState} {e e' : SphereClosureMap} (h : InteriorCut 2 x side d e) (h' : InteriorCut 2 x side d' e')
    (g : GoodReading d.1) (g' : GoodReading d'.1) {ℓ ℓ' : ℝ} (hℓ : 0 < ℓ) (hℓ' : 0 < ℓ')
    (c : CircleLength d.2.2 ℓ) (c' : CircleLength d'.2.2 ℓ') : ℓ = ℓ' := by
  obtain ⟨a, ha⟩ := cut_automorphism h h'
  have hd : d = diskState 2 d.1 := by obtain ⟨M, φ, -, -, -, -, -, -, h0, -⟩ := h; exact h0
  have hd' : d' = diskState 2 d'.1 := by obtain ⟨M, φ, -, -, -, -, -, -, h0, -⟩ := h'; exact h0
  have m := chart_mass hℓ (by rw [← hd]; exact c)
  have m' := chart_mass hℓ' (by rw [← hd']; exact c')
  have q := ((h4.2.2 2 (Or.inr rfl)).2.2.2 _ g'.1 a).2
  rw [← ha, g.2, g'.2] at q
  rw [q, Measure.map_apply (measurable_autInv a) MeasurableSet.univ, preimage_univ, m'] at m
  exact ((ENNReal.ofReal_eq_ofReal_iff hℓ'.le hℓ.le).1 m).symm

/-- All proper records of one loop have the same length, whichever side is the designated one. -/
theorem pair_length (h4 : CriticalFK.S04.U4_3_intrinsic_version) {s : ST2.State} {η : ST3.Loop} {b b' : Bool}
    {p p' : QuantumPair} {e e' : Bool → SphereClosureMap} (h : ActualPair 2 (s, η, b) p e) (h' : ActualPair 2 (s, η, b') p' e')
    (g : ProperPair p) (g' : ProperPair p') : p.1.1 = p'.1.1 := by
  obtain ⟨a1, -, -, -, -, a2, a3, -, -, a4, a5, -⟩ := h
  obtain ⟨b1, -, -, -, -, b2, b3, -, -, b4, b5, -⟩ := h'
  have t : ∀ c : Bool, ∀ {sd d e}, InteriorCut 2 (s, η, c) sd d e → InteriorCut 2 (s, η, true) sd d e := fun _ _ _ _ h => h
  dsimp only at a2 a3 b2 b3
  cases b <;> cases b'
  · exact cut_length h4 (t _ a2) (t _ b2) g.1 g'.1 a1 b1 a4 b4
  · exact cut_length h4 (t _ a2) (t _ b3) g.1 g'.2 a1 b1 a4 b5
  · exact cut_length h4 (t _ a3) (t _ b2) g.2 g'.1 a1 b1 a5 b4
  · exact cut_length h4 (t _ a2) (t _ b2) g.1 g'.1 a1 b1 a4 b4

theorem intrinsicLength_eq (h4 : CriticalFK.S04.U4_3_intrinsic_version) : ∀ s η side p e,
    ActualPair 2 (s, η, side) p e → ProperPair p → intrinsicLength s η = p.1.1 := by
  intro s η side p e h g
  have hex : ∃ (p : QuantumPair) (side : Bool) (e : Bool → SphereClosureMap),
    ActualPair 2 (s, η, side) p e ∧ ProperPair p := ⟨p, side, e, h, g⟩
  unfold intrinsicLength
  rw [dite_eq_left hex]
  obtain ⟨b, e', h1, h2⟩ := hex.choose_spec
  exact pair_length h4 h1 h h2 g

end CriticalFK.P189
