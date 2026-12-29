import CriticalFK.P87Vague
import CriticalFK.S04Statements5Repair
import MoT.S03A4
import MoT.S03A9AD
import MoT.S03A2M

/-! The rule of a general charge for one good field, all charts, all charges
and all continuous additions at once (paper, p. 39). -/

set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical
namespace CriticalFK.P87
open S04 MoT.S03S2 MoT.Sk03

section
variable {X : Type} [MetricSpace X] [ProperSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] {V U : Set X} {F G : X → X}

theorem Inj.of_open (hV : IsOpen V) (hm : MapsTo F V U) (hc : ContinuousOn F V)
    (ho : ∀ B ⊆ V, IsOpen B → IsOpen (F '' B)) (hl : ∀ x ∈ V, G (F x) = x) : Inj V U F G := by
  refine ⟨hV, ho V subset_rfl hV, hm, hc, ?_, hl⟩
  refine (continuousOn_open_iff (ho V subset_rfl hV)).2 fun O hO => ?_
  have he : F '' V ∩ G ⁻¹' O = F '' (V ∩ O) := by
    ext w
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, h⟩
      have h' : G (F t) ∈ O := h
      rw [hl t ht] at h'
      exact ⟨t, ⟨ht, h'⟩, rfl⟩
    · rintro ⟨t, ⟨ht, h⟩, rfl⟩
      exact ⟨mem_image_of_mem F ht, by show G (F t) ∈ O; rwa [hl t ht]⟩
  rw [he]
  exact ho _ inter_subset_left (hV.inter hO)

theorem Inj.pull_smul (h : Inj V U F G) (a : ℝ≥0∞) (m : Measure X) :
    pull V F G (a • m) = a • pull V F G m := by
  rw [pull, Measure.restrict_smul, Measure.map_smul _ (h.aemeas m subset_rfl),
    Measure.restrict_smul]
  rfl
end

variable {U V : Window}

theorem conf_inj {f : ℂ → ℂ} (hf : Conf f V U) {G : ℂ → ℂ} (hG : ∀ z ∈ points V, G (f z) = z) :
    Inj (points V) (points U) f G :=
  Inj.of_open V.isOpen hf.maps hf.diff.continuousOn (S03A4.conf_opn hf) hG

theorem source_inj {f : ℂ → ℂ} (hf : Conf f V U) :
    Inj (points V) (points U) f (sourceInverse V f) :=
  conf_inj hf fun _ hz => sourceInverse_left hf hz

variable {I J : Set ℝ}

theorem collar_bulk_inj (c : Collar U V I J) : Inj (points V) (points U) c.map c.inv :=
  conf_inj c.edge_chart.1 fun z hz => c.inverse z (c.extension_contains (Or.inl hz))

theorem collar_edge_inj (hJ : FlatEdge U J) (c : Collar U V I J) :
    Inj I J c.edge (fun y : ℝ => (c.inv (y : ℂ)).re) := by
  have h := S03A4.edge_isChart hJ c.edge_chart
  refine Inj.of_open h.openV h.maps h.cont h.opn fun x hx => ?_
  show (c.inv (c.edge x : ℂ)).re = x
  rw [← c.edge_values x hx, c.inverse _ (c.extension_contains (Or.inr (mem_image_of_mem _ hx))),
    Complex.ofReal_re]

theorem collar_deriv_ne (c : Collar U V I J) {z : ℂ} (hz : z ∈ points V ∪ onLine I) :
    deriv c.map z ≠ 0 :=
  QuantumZipper.CA.deriv_ne_zero_of_injOn c.extension_open c.analytic.differentiableOn c.injective
    (c.extension_contains hz)

theorem collar_log_cont (c : Collar U V I J) :
    ContinuousOn (fun z => Real.log ‖deriv c.map z‖) (points V ∪ onLine I) :=
  ContinuousOn.log ((c.analytic.deriv.continuousOn.mono c.extension_contains).norm)
    fun _ hz => norm_ne_zero_iff.2 (collar_deriv_ne c hz)

theorem conf_log_cont {f : ℂ → ℂ} (hf : Conf f V U) :
    ContinuousOn (fun z => Real.log ‖deriv f z‖) (points V) :=
  ContinuousOn.log ((hf.diff.deriv V.isOpen).continuousOn.norm)
    fun _ hz => norm_ne_zero_iff.2 (hf.deriv_ne hz)

/-- The field of charge `q` is the field of the charge `Q η` with a continuous addition. -/
theorem charged_eq {f : ℂ → ℂ} (hf : Conf f V U) (η q : ℝ) {u : ℂ → ℝ}
    (hu : ContinuousOn u (points V)) (h : Fld U) :
    chargedField (V := V) q f u h =
      chg η V f h + regular V (fun z => (q - Q η) * Real.log ‖deriv f z‖ + u z) := by
  have hL := conf_log_cont hf
  have h1 : ContinuousOn (fun z => q * Real.log ‖deriv f z‖ + u z) (points V) :=
    (continuousOn_const.mul hL).add hu
  have h2 : ContinuousOn (fun z => (q - Q η) * Real.log ‖deriv f z‖ + u z) (points V) :=
    (continuousOn_const.mul hL).add hu
  refine fext fun φ => ?_
  obtain ⟨ψ, hψ, -⟩ := Lib.N21_2Fin.exists_push hf.diff hf.inj hf.maps φ
  unfold chargedField chg
  rw [add_app, hψ.apply hf.diff hf.inj hf.maps h1, hψ.apply hf.diff hf.inj hf.maps (hf.corr_cont η),
    reg_apply (loc_cont h2), add_assoc,
    ← integral_add (int_test (loc_cont (hf.corr_cont η)) φ) (int_test (loc_cont h2) φ)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [corr]
  ring

theorem edgeLen_local (η : ℝ) (h : Fld U) :
    edgeLen η J h Jᶜ = 0 ∧ ∀ K, IsCompact K → K ⊆ J → edgeLen η J h K < ⊤ := by
  unfold edgeLen
  split_ifs with H
  · exact ⟨H.choose_spec.1, H.choose_spec.2.1⟩
  · exact ⟨by simp, by simp⟩

theorem qArea_local (η : ℝ) (h : Fld U) :
    qArea η h (points U)ᶜ = 0 ∧ ∀ K, IsCompact K → K ⊆ points U → qArea η h K < ⊤ := by
  unfold qArea
  split_ifs with H
  · exact ⟨H.choose_spec.1, H.choose_spec.2.1⟩
  · exact ⟨by simp, by simp⟩

/-- **Boundary, exponential form.** -/
theorem edge_charged {η : ℝ} (hη : η ∈ Ioo (0:ℝ) 2) (hJ : FlatEdge U J) {h : Fld U}
    (H : EdgeGood η J h) (c : Collar U V I J) (q : ℝ) {u : ℂ → ℝ}
    (hu : ContinuousOn u (points V ∪ onLine I)) :
    edgeLen η I (chargedField (V := V) q c.map u h) =
      (boundaryPull c (edgeLen η J h)).withDensity (fun x => ENNReal.ofReal
        (Real.exp (η / 2 * ((q - Q η) * Real.log ‖deriv c.map (x:ℂ)‖ + u (x:ℂ))))) := by
  obtain ⟨-, -, h3, h4⟩ := S03A4.edge_chart hη hJ H c.edge_chart
  have hw : ContinuousOn (fun z => (q - Q η) * Real.log ‖deriv c.map z‖ + u z)
      (points V ∪ onLine I) := (continuousOn_const.mul (collar_log_cont c)).add hu
  rw [charged_eq c.edge_chart.1 η q (hu.mono subset_union_left) h,
    S03A9A.edge_add c.edge_chart.2.1 h3 hw,
    (collar_edge_inj hJ c).eq_pull (edgeLen_local η _).1 h4]
  rfl

/-- **Area, exponential form.** -/
theorem area_charged {η : ℝ} (hη : η ∈ Ioo (0:ℝ) 2) {h : Fld U} (H : AreaGood η h) {f G : ℂ → ℂ}
    (hf : Conf f V U) (hG : ∀ z ∈ points V, G (f z) = z) (q : ℝ) {u : ℂ → ℝ}
    (hu : ContinuousOn u (points V)) :
    qArea η (chargedField (V := V) q f u h) =
      (pull (points V) f G (qArea η h)).withDensity (fun z => ENNReal.ofReal
        (Real.exp (η * ((q - Q η) * Real.log ‖deriv f z‖ + u z)))) := by
  obtain ⟨h3, h4⟩ := S03A4.area_chart hη H hf
  have hw : ContinuousOn (fun z => (q - Q η) * Real.log ‖deriv f z‖ + u z) (points V) :=
    (continuousOn_const.mul (conf_log_cont hf)).add hu
  rw [charged_eq hf η q hu h, (S03A2M.area_add hη h3 hw).2,
    (conf_inj hf hG).eq_pull (qArea_local η _).1 h4]

theorem boundaryCharge_eq {η : ℝ} (hη : η ∈ Ioo (0:ℝ) 2) (q : ℝ) :
    boundaryCharge η q = η / 2 * (q - Q η) := by
  have := S03A4.gamma_Q_edge hη
  unfold boundaryCharge
  linarith

theorem bulkCharge_eq {η : ℝ} (hη : η ∈ Ioo (0:ℝ) 2) (q : ℝ) :
    bulkCharge η q = η * (q - Q η) := by
  have := S03A4.gamma_Q hη
  unfold bulkCharge
  linarith

/-- U4.3-charge-factor, repaired form, without any hypothesis. -/
theorem U4_3_charge_factor_repaired_of : CriticalFK.S04.U4_3_charge_factor_repaired := by
  refine ⟨fun η hη => ⟨by rw [boundaryCharge_eq hη]; ring, by rw [bulkCharge_eq hη]; ring⟩, ?_, ?_⟩
  · intro U J hJ P _ hP η hη
    filter_upwards [S03A9A.edge_good hη hJ hP] with h H
    intro V I c q u hu
    rw [edge_charged hη hJ H c q hu]
    refine withDensity_congr_ae ?_
    have hI : ∀ᵐ x ∂boundaryPull c (edgeLen η J h), x ∈ I := by
      rw [ae_iff]
      exact pull_off (F := c.edge) (G := fun y : ℝ => (c.inv (y : ℂ)).re) c.edge_chart.2.1.1 _
    filter_upwards [hI] with x hx
    have hp : 0 < ‖deriv c.map (x:ℂ)‖ :=
      norm_pos_iff.2 (collar_deriv_ne c (Or.inr (mem_image_of_mem _ hx)))
    rw [Real.rpow_def_of_pos hp, ← Real.exp_add, boundaryCharge_eq hη]
    congr 2
    ring
  · intro U P _ hP η hη
    filter_upwards [S03A9A.area_good hη hP] with h H
    intro V f q u hf hu A hA hAV
    have hi := source_inj hf
    have hw : ContinuousOn (fun z => ENNReal.ofReal
        (Real.exp (η * ((q - Q η) * Real.log ‖deriv f z‖ + u z)))) (points V) :=
      ENNReal.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul ((continuousOn_const.mul (conf_log_cont hf)).add hu)))
    rw [area_charged hη H hf (fun _ hz => sourceInverse_left hf hz) q hu, withDensity_apply _ hA]
    have hm := (hw.aemeasurable (μ := pull (points V) f (sourceInverse V f) (qArea η h))
      V.isOpen.measurableSet).mono_measure (Measure.restrict_mono hAV le_rfl)
    rw [hi.pull_restrict _ hA hAV] at hm ⊢
    rw [lintegral_map' hm (hi.aemeas _ hAV)]
    refine setLIntegral_congr_fun (hi.measurableSet hA hAV) fun w hw => ?_
    have hp : 0 < ‖deriv f (sourceInverse V f w)‖ :=
      norm_pos_iff.2 (hf.deriv_ne (sourceInverse_mem (image_mono hAV hw)).1)
    show ENNReal.ofReal _ = ENNReal.ofReal _
    rw [Real.rpow_def_of_pos hp, ← Real.exp_add, bulkCharge_eq hη]
    congr 2
    ring

end CriticalFK.P87
