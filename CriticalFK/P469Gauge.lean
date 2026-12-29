import CriticalFK.P282Chart
import CriticalFK.P291Match
import CriticalFK.S44StatementsNest

/-! A measurable canonical representative of a pair of fields, for the
exactly dilation-invariant tests in `Q14_link`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P469
open S41 S44

theorem chg_zero {U : Window} (V : Window) (f : ℂ → ℂ) (h : Fld U) :
    chg 0 V f h = pullAdd V f (fun _ => 0) h := by
  unfold MoT.chg MoT.corr MoT.Q QuantumZipper.Qc
  simp

def dilDuo (a : ℝ) (x : Duo) : Duo :=
  (chg 2 hWin (mulChart a) x.1, chg 0 hWin (mulChart a) x.2)

theorem dilDuo_eq (a : ℝ) (x : Duo) : dilDuo a x =
    (chg 2 hWin (mulChart a) x.1, pullAdd hWin (mulChart a) (fun _ => 0) x.2) := by
  rw [dilDuo, chg_zero]

theorem dilDuo_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : Duo) :
    dilDuo b (dilDuo a x) = dilDuo (a * b) x := by
  apply Prod.ext <;> dsimp only [dilDuo]
  all_goals rw [S05M4.chg_mul_mul _ (conf_mul_half ha) (conf_mul_half hb),
    Complex.ofReal_mul]

theorem dilDuo_one (x : Duo) : dilDuo 1 x = x := by
  have he : mulChart ((1 : ℝ) : ℂ) = id := funext fun z => by simp [mulChart]
  simp only [dilDuo, he, chg_id, Prod.mk.eta]

theorem measurable_dilDuo : Measurable fun p : Duo × ℝ => dilDuo (Real.exp p.2) p.1 := by
  unfold dilDuo
  apply Measurable.prodMk
  · change Measurable ((fun q : HField × ℝ => chg 2 hWin (mulChart (Real.exp q.2)) q.1) ∘
      (fun p : Duo × ℝ => (p.1.1, p.2)))
    exact (S13K.measurable_dil 2).comp (measurable_fst.fst.prodMk measurable_snd)
  · change Measurable ((fun q : HField × ℝ => chg 0 hWin (mulChart (Real.exp q.2)) q.1) ∘
      (fun p : Duo × ℝ => (p.1.2, p.2)))
    exact (S13K.measurable_dil 0).comp (measurable_fst.snd.prodMk measurable_snd)

theorem dil_mass {h : HField} (hD : P282.Dil 2 h) (hM : P282.Mass 2 h)
    {a : ℝ} (ha : 0 < a) : P282.Mass 2 (chg 2 hWin (mulChart a) h) := by
  unfold P282.Mass
  rw [hD a ha, Measure.map_apply (measurable_const_mul _) MeasurableSet.univ,
    preimage_univ]
  exact hM

theorem dil_rule {h : HField} (hD : P282.Dil 2 h) {a : ℝ} (ha : 0 < a) :
    P282.Dil 2 (chg 2 hWin (mulChart a) h) := by
  intro b hb
  rw [S05M4.chg_mul_mul 2 (conf_mul_half ha) (conf_mul_half hb),
    ← Complex.ofReal_mul, hD (a * b) (mul_pos ha hb), hD a ha,
    Measure.map_map (measurable_const_mul _) (measurable_const_mul _)]
  congr 1
  funext t
  simp only [Function.comp_apply, mul_inv_rev, mul_assoc]

theorem dil_good {h : HField} {a : ℝ} (ha : 0 < a) :
    (P282.Dil 2 (chg 2 hWin (mulChart a) h) ∧
      P282.Mass 2 (chg 2 hWin (mulChart a) h)) ↔
        (P282.Dil 2 h ∧ P282.Mass 2 h) := by
  constructor
  · rintro ⟨hD, hM⟩
    have h := And.intro (dil_rule hD (inv_pos.2 ha)) (dil_mass hD hM (inv_pos.2 ha))
    rwa [P291.dil_inv ha] at h
  · rintro ⟨hD, hM⟩
    exact ⟨dil_rule hD ha, dil_mass hD hM ha⟩

theorem ae_mass_D2 : ∀ᵐ h ∂D2, P282.Mass 2 h := by
  filter_upwards [P291.nice_bead 2, P291.len_fin] with h hh hf
  exact P282.mass_of le_rfl (P291.len_pos hh .left) (hf .left) (hf .right)

theorem exists_gauge_set : ∃ G : Set HField,
    MeasurableSet G ∧ (∀ h ∈ G, P282.Dil 2 h ∧ P282.Mass 2 h) ∧
    (∀ᵐ h ∂D2, h ∈ G) ∧
    ∀ a : ℝ, 0 < a → ∀ h, chg 2 hWin (mulChart a) h ∈ G ↔ h ∈ G := by
  have hD := P282.ae_dil 2 (show (2 : ℝ) ∈ Ioc 0 2 from ⟨by norm_num, le_rfl⟩) ae_mass_D2
  obtain ⟨G, hm, hg, ha, hi⟩ := S34J1.exists_inv
    (ν := (volume : Measure ℝ)) (S13K.measurable_dil 2) (hD.and ae_mass_D2)
    (fun h t => dil_good (Real.exp_pos t))
  have hforward (a : ℝ) (ha : 0 < a) : ∀ h ∈ G, chg 2 hWin (mulChart a) h ∈ G := by
    refine hi _ (fun t => t + Real.log a)
      (measurePreserving_add_right volume (Real.log a)).quasiMeasurePreserving ?_
    intro h t
    rw [S05M4.chg_mul_mul 2 (conf_mul_half ha) (conf_mul_half (Real.exp_pos t)),
      Real.exp_add, Real.exp_log ha, ← Complex.ofReal_mul, mul_comm a]
  refine ⟨G, hm, hg, ha, fun a ha h => ⟨fun hx => ?_, hforward a ha h⟩⟩
  have h := hforward a⁻¹ (inv_pos.2 ha) _ hx
  rwa [P291.dil_inv ha] at h

/-- A total Borel radius, positive even off the finite-mass event. -/
def gaugeRadius (h : HField) : ℝ := if P282.Mass 2 h then medianRadius 2 h else 1

theorem measurable_gaugeRadius : Measurable gaugeRadius := P282.measurable_median 2

theorem gaugeRadius_pos (h : HField) : 0 < gaugeRadius h := by
  unfold gaugeRadius
  split_ifs with hm
  · exact P282.median_pos le_rfl hm
  · exact zero_lt_one

def gaugeDuo (G : Set HField) (x : Duo) : Duo :=
  if x.1 ∈ G then dilDuo (gaugeRadius x.1) x else (0, 0)

theorem measurable_gaugeDuo {G : Set HField} (hG : MeasurableSet G) :
    Measurable (gaugeDuo G) := by
  have hm := measurable_dilDuo.comp
    (measurable_id.prodMk (Real.measurable_log.comp (measurable_gaugeRadius.comp measurable_fst)))
  change Measurable (fun x : Duo => dilDuo (Real.exp (Real.log (gaugeRadius x.1))) x) at hm
  have he : (fun x : Duo => dilDuo (Real.exp (Real.log (gaugeRadius x.1))) x) =
      fun x => dilDuo (gaugeRadius x.1) x :=
    funext fun x => by rw [Real.exp_log (gaugeRadius_pos x.1)]
  rw [he] at hm
  exact hm.ite (hG.preimage measurable_fst) measurable_const

theorem gaugeDuo_dil {G : Set HField}
    (hg : ∀ h ∈ G, P282.Dil 2 h ∧ P282.Mass 2 h)
    (hi : ∀ a : ℝ, 0 < a → ∀ h, chg 2 hWin (mulChart a) h ∈ G ↔ h ∈ G)
    {a : ℝ} (ha : 0 < a) (x : Duo) : gaugeDuo G (dilDuo a x) = gaugeDuo G x := by
  by_cases hx : x.1 ∈ G
  · have hx' := (hi a ha x.1).2 hx
    obtain ⟨hD, hM⟩ := hg x.1 hx
    have hM' := dil_mass hD hM ha
    simp only [gaugeDuo, dilDuo, hx, hx', ite_true, gaugeRadius, hM, hM', ite_true]
    change dilDuo (medianRadius 2 (chg 2 hWin (mulChart a) x.1)) (dilDuo a x) =
      dilDuo (medianRadius 2 x.1) x
    rw [P282.median_dil hD ha,
      dilDuo_mul ha (mul_pos (inv_pos.2 ha) (P282.median_pos le_rfl hM)),
      mul_inv_cancel_left₀ ha.ne']
  · have hx' : (dilDuo a x).1 ∉ G := fun h => hx ((hi a ha x.1).1 h)
    simp only [gaugeDuo, hx, hx', ite_false]

theorem invariant_gauge_test {G : Set HField}
    (hg : ∀ h ∈ G, P282.Dil 2 h ∧ P282.Mass 2 h)
    (hi : ∀ a : ℝ, 0 < a → ∀ h, chg 2 hWin (mulChart a) h ∈ G ↔ h ∈ G)
    (F : Duo → ℝ≥0∞) : DuoInvariant (F ∘ gaugeDuo G) := by
  intro x a ha
  change F (gaugeDuo G _) = F (gaugeDuo G x)
  rw [← dilDuo_eq, gaugeDuo_dil hg hi ha]

end CriticalFK.P469

#print axioms CriticalFK.P469.exists_gauge_set
#print axioms CriticalFK.P469.measurable_gaugeDuo
#print axioms CriticalFK.P469.invariant_gauge_test
