import CriticalFK.P88Moved
import CriticalFK.P90Units
import CriticalFK.P90InverseGamma
import MoT.S26TR16B
import MoT.S06P9A
import CriticalFK.P91Marking
import MoT.S34J1D
import MoT.S03A5

/-! P104: half-plane fields whose area and length may be read in every chart; an invariant Borel version. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint MoT
open scoped ENNReal
namespace CriticalFK.P104
open MoT.Anc6 (toStrip ofStrip)
open MoT.For (diskSeed)
open S04
open MoT.S34J1 (Full2)
open P88 (moved act autM)

/-- Area and length of `k` are good in every chart, the area is finite and positive. -/
structure Fine (γ : ℝ) (k : HField) : Prop where
  full : Full2 γ k
  area : Sk03.AreaGood γ k
  fin : qArea γ k univ ≠ ⊤
  pos : qArea γ k univ ≠ 0
  supp : ∀ O ⊆ points hWin, IsOpen O → O.Nonempty → qArea γ k O ≠ 0

variable {γ : ℝ}

theorem act_onto (g : DiskAut) : ConfOnto (act g) hWin hWin := by
  refine ⟨(P88.conf_act g).diff, (P88.conf_act g).maps, (P88.conf_act g).inj, fun w hw => ?_⟩
  refine ⟨act (P88.autI g) w, (P88.conf_act _).maps hw, ?_⟩
  have h1 := P88.conf_cayley.maps hw
  have h2 : ‖S04.cayley w‖ < 1 := P88.mem_disk.1 h1
  show uncayley (autMap g (S04.cayley (act (P88.autI g) w))) = w
  rw [P88.cayley_act hw, P88.autMap_autI g h2.le, P88.uncayley_cayley (le_of_lt hw)]

theorem area_onto (hγ : γ ∈ Ioo (0 : ℝ) 2) {k : HField} (H : Sk03.AreaGood γ k) {f : ℂ → ℂ} (hf : ConfOnto f hWin hWin) :
    qArea γ (chg γ hWin f k) univ = qArea γ k univ := by
  rw [S13R1.qArea_inter, univ_inter, S13R1.qArea_inter k, univ_inter, (S03A4.area_chart hγ H hf.conf).2 _ Subset.rfl hWin.isOpen.measurableSet,
    hf.2.image_eq]

theorem Fine.onto (hγ : γ ∈ Ioo (0 : ℝ) 2) {k : HField} (H : Fine γ k) {f : ℂ → ℂ} (hf : ConfOnto f hWin hWin) : Fine γ (chg γ hWin f k) := by
  refine ⟨?_, (S03A4.area_chart hγ H.area hf.conf).1, by rw [area_onto hγ H.area hf]; exact H.fin, by rw [area_onto hγ H.area hf]; exact H.pos,
    fun O hO hOo hOn => ?_⟩
  swap
  · rw [(S03A4.area_chart hγ H.area hf.conf).2 O hO hOo.measurableSet]
    exact H.supp _ (hf.2.mapsTo.mono_left hO).image_subset
      (QuantumZipper.CA.isOpen_image_of_injOn hWin.isOpen hf.1 hf.2.injOn hOo hO) (hOn.image f)
  obtain ⟨g, hg⟩ := S03J2.half_eq hf
  have : chg γ hWin f k = chg γ hWin (QuantumZipper.CA.realMobius (g 0 0) (g 0 1) (g 1 0) (g 1 1)) k := S03S2.chg_congr' γ hg k
  rw [this]; exact H.full.chart hγ (S03J2.det_pos g)

theorem Fine.shift (hγ : γ ∈ Ioo (0 : ℝ) 2) {k : HField} (H : Fine γ k) (c : ℝ) : Fine γ (IGBlueprint.shift k c) := by
  obtain ⟨h1, h2⟩ := S09D2.area_shift hγ H.area c univ
  refine ⟨(S34J1.full2_shift hγ c).2 H.full, h1, ?_, ?_, fun O hO hOo hOn => ?_⟩
  · rw [h2]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top H.fin
  · rw [h2]; exact mul_ne_zero (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' H.pos
  · rw [(S09D2.area_shift hγ H.area c O).2]; exact mul_ne_zero (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' (H.supp O hO hOo hOn)

theorem moved_shift (g : DiskAut) (k : HField) (c : ℝ) : moved γ g (IGBlueprint.shift k c) = IGBlueprint.shift (moved γ g k) c :=
  S08J.chg_shift (P88.conf_act g) k c

theorem moved_one (k : HField) (g : DiskAut) : moved γ (P88.autI g) (moved γ g k) = k := by
  unfold moved
  rw [chg_comp γ (P88.conf_act g) (P88.conf_act _)]
  refine (S03S2.chg_congr' γ (g := id) (fun w hw => ?_) k).trans (chg_id γ k)
  have h2 : ‖S04.cayley w‖ < 1 := P88.mem_disk.1 (P88.conf_cayley.maps hw)
  show uncayley (autMap g (S04.cayley (act (P88.autI g) w))) = w
  rw [P88.cayley_act hw, P88.autMap_autI g h2.le, P88.uncayley_cayley (le_of_lt hw)]

theorem fine_moved (hγ : γ ∈ Ioo (0 : ℝ) 2) (g : DiskAut) (k : HField) : Fine γ (moved γ g k) ↔ Fine γ k :=
  ⟨fun h => by rw [← moved_one k g]; exact h.onto hγ (act_onto _), fun h => h.onto hγ (act_onto g)⟩

theorem fine_shift (hγ : γ ∈ Ioo (0 : ℝ) 2) (c : ℝ) (k : HField) : Fine γ (IGBlueprint.shift k c) ↔ Fine γ k := by
  refine ⟨fun h => ?_, fun h => h.shift hγ c⟩
  have := h.shift hγ (-c)
  rwa [S04C3.shift_shift, add_neg_cancel, S34J1.shift_zero'] at this

theorem zrange (h : S04.Subcritical γ) : Zip.Range γ := P90.subcritical_two h

/-- The total area of the disk of perimeter `gap γ` is positive and finite. -/
theorem area_mass (h : S04.Subcritical γ) : ∀ᵐ k ∂diskAt γ 2 (gap γ * 1), qArea γ k univ ≠ ⊤ ∧ qArea γ k univ ≠ 0 := by
  have hγ := P90.sub_mem h
  have h1 : initialAreaLaw γ 1 = diskAreaLaw (S04.shape γ) (boundaryScaleBelow γ * 1) := (P90.scale_spec h).2 1 one_pos
  have h2 : ∀ᵐ v ∂diskAreaLaw (S04.shape γ) (boundaryScaleBelow γ * 1), 0 < v := by
    unfold diskAreaLaw
    rw [ae_withDensity_iff (P90.measurable_areaDensity _ _)]
    exact .of_forall fun v hv => not_le.1 fun h0 => hv (P90.areaDensity_nonpos h0)
  rw [← h1] at h2
  have hT : Measurable (chg γ quantumStrip Complex.exp : HField → StripField) := measurable_chg γ S06O2.conf_exp
  have hN : Measurable fun h : StripField => (stripAreaBelow γ h univ).toReal := by
    show Measurable fun h : StripField => ((ENNReal.ofReal (2 * (2 - γ)))⁻¹ * qArea γ h univ).toReal
    exact ((P90.measurable_stripArea γ).const_mul _).ennreal_toReal
  have h3 : ∀ᵐ k ∂diskAt γ 2 (gap γ * 1), 0 < (stripAreaBelow γ (chg γ quantumStrip Complex.exp k) univ).toReal :=
    ae_of_ae_map hT.aemeasurable (ae_of_ae_map (f := fun h : StripField => (stripAreaBelow γ h univ).toReal) hN.aemeasurable h2)
  filter_upwards [h3, P90.area_strip_disk hγ (gap γ * 1)] with k k1 k2
  have k3 : 0 < ((ENNReal.ofReal (2 * (2 - γ)))⁻¹ * qArea γ (toStrip γ k) univ).toReal := k1
  rw [k2, ENNReal.toReal_mul] at k3
  exact ⟨fun h0 => by rw [h0] at k3; simp at k3, fun h0 => by rw [h0] at k3; simp at k3⟩

theorem seed_fine (h : S04.Subcritical γ) : ∀ᵐ k ∂diskSeed γ, Fine γ k := by
  have hγ := P90.sub_mem h
  have h1 := area_mass h
  rw [For.diskAt_eq_resize] at h1
  have h0 := (S26TR16.seed_ac γ).ae_le ((S03A5.diffuse_support hγ).1 hWin _ (S26TR16.zero_loc γ (wedgeDrift γ 2)))
  filter_upwards [S34J1.seed_full2 (zrange h), S26TR16.seed_good hγ, h0,
    ae_of_ae_map (S26TR16.measurable_size γ (gap γ * 1)).aemeasurable h1] with k k1 k2 k6 k3
  have k4 := (S09D2.area_shift hγ k2.1 ((γ / 2)⁻¹ * Real.log (gap γ * 1 / perimeter γ k)) univ).2
  change qArea γ (IGBlueprint.shift k _) univ ≠ ⊤ ∧ qArea γ (IGBlueprint.shift k _) univ ≠ 0 at k3
  rw [k4] at k3
  have k5 := (ENNReal.ofReal_pos.2 (Real.exp_pos (γ * ((γ / 2)⁻¹ * Real.log (gap γ * 1 / perimeter γ k))))).ne'
  exact ⟨k1, k2.1, fun h0 => k3.1 (by rw [h0, ENNReal.mul_top k5]), fun h0 => k3.2 (by rw [h0, mul_zero]),
    fun O hO hOo hOn => (k6.2 O hO hOo hOn).ne'⟩

instance : StandardBorelSpace DiskAut :=
  MeasurableSet.standardBorel ((measurableSet_lt measurable_fst.norm measurable_const).inter
    (measurableSet_eq_fun measurable_snd.norm measurable_const))

/-- **An invariant Borel set of good fields**, of full measure for the ordinary disks of all perimeters. -/
theorem exists_fine (h : S04.Subcritical γ) : ∃ A : Set HField, MeasurableSet A ∧ (∀ k ∈ A, Fine γ k) ∧
    (∀ g : DiskAut, ∀ k ∈ A, moved γ g k ∈ A) ∧ ∀ s : ℝ, ∀ᵐ ω ∂shapeLaw γ, ofStrip γ (S04.diskField γ s ω) ∈ A := by
  have hγ := P90.sub_mem h
  have : IsProbabilityMeasure (diskSeed γ) := MoT.GEN.isProb_diskSeed hγ
  have hT : Measurable fun q : HField × (DiskAut × ℝ) => IGBlueprint.shift (moved γ q.2.1 q.1) q.2.2 :=
    S04C3.meas_shift (Measurable.comp (g := fun p : DiskAut × HField => moved γ p.1 p.2) (f := fun q : HField × (DiskAut × ℝ) => (q.2.1, q.1))
      (P88.measurable_moved γ) (measurable_snd.fst.prodMk measurable_fst)) measurable_snd.snd
  have : NeZero (automorphismLaw.prod (volume : Measure ℝ)) := ⟨fun h0 => by
    have h1 := congrArg (fun μ : Measure (DiskAut × ℝ) => μ univ) h0
    simp only [← univ_prod_univ, Measure.prod_prod, measure_univ, Real.volume_univ, Measure.coe_zero, Pi.zero_apply, one_mul] at h1
    exact ENNReal.top_ne_zero h1⟩
  obtain ⟨A, h1, h2, h3, h4⟩ := S34J1.exists_inv (ν := automorphismLaw.prod (volume : Measure ℝ)) hT (seed_fine h) fun k g => by
    show Fine γ (IGBlueprint.shift (moved γ g.1 k) g.2) ↔ _
    rw [fine_shift hγ, fine_moved hγ]
  have a1 : ∀ g : DiskAut, ∀ k ∈ A, moved γ g k ∈ A := fun g => by
    refine h4 (moved γ g) (fun q => (autM g q.1, q.2)) ?_ fun k q => ?_
    · exact S34J1.quasi_prod (P88.qmp_left g) (Measure.QuasiMeasurePreserving.id volume)
    · show IGBlueprint.shift (moved γ q.1 (moved γ g k)) q.2 = IGBlueprint.shift (moved γ (autM g q.1) k) q.2
      rw [P88.moved_moved]
  have a2 : ∀ c, ∀ k ∈ A, IGBlueprint.shift k c ∈ A := fun c => by
    refine h4 (fun k => IGBlueprint.shift k c) (fun q => (q.1, q.2 + c)) ?_ fun k q => ?_
    · exact S34J1.quasi_prod (Measure.QuasiMeasurePreserving.id automorphismLaw) (measurePreserving_add_right volume c).quasiMeasurePreserving
    · show IGBlueprint.shift (moved γ q.1 (IGBlueprint.shift k c)) q.2 = IGBlueprint.shift (moved γ q.1 k) (q.2 + c)
      rw [moved_shift, S04C3.shift_shift, add_comm c]
  refine ⟨A, h1, h2, a1, fun s => ?_⟩
  have h5 : ∀ᵐ k ∂diskHalfLaw γ s, k ∈ A := by
    rw [P91.half_law h, For.diskAt_eq_resize]
    refine (ae_map_iff (S26TR16.measurable_size γ _).aemeasurable h1).2 (h3.mono fun k hk => ?_)
    exact a2 _ k hk
  have h6 : Measurable fun ω => ofStrip γ (S04.diskField γ s ω) := by
    refine (P91.measurable_ofStrip γ).comp ?_
    rw [P91.diskField_eq h.2.ne]; exact P90.measurable_field _ _
  exact ae_of_ae_map h6.aemeasurable h5

end CriticalFK.P104
