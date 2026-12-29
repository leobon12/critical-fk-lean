import CriticalFK.P466Pull
import IGBlueprint.Lib.ExtYuTip

/-!
# An injective half path up to a time is a Loewner trace

`stopped`: a driver `v` of the path `a` up to the time `c`, which extends a given driver of the capacity clock, together with a trace on `[0,∞)`
which is the path up to `c`.  (The first part is the proof of `IGBlueprint.Lib.N79_1RulWst.exists_v` for a given driver.)
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace CriticalFK.P466
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin IGBlueprint.Lib.N79_1RulWst
open InteractingSLE InteractingSLE.Coupling InteractingSLE.Restart InteractingSLE.Ito InteractingSLE.YuanCorollary13
open QuantumZipper (fwdHull fwdMap)
open IGBlueprint.Lib.N29_8Fin (cap_strict)

variable {a : HalfPath}

theorem exists_v_of (ha : a.valid) (hi : Function.Injective a.η) {d : ℝ≥0 → ℝ} (hd : a.driven d) (c : ℝ≥0) : ∃ v : ℝ≥0 → ℝ,
    Continuous v ∧ v 0 = 0 ∧ (∀ t ≤ c, Kf a t = fwdHull (rpath v) (a.cap t)) ∧ ∀ t ≤ c, v (a.cap t) = d t := by
  obtain ⟨h0, ⟨b, hb, e1⟩, w, e2, h3⟩ := id hd
  have hr' : ∀ c, Icc 0 (a.cap c) ⊆ range a.cap := fun c => by
    have := intermediate_value_Icc (zero_le (a := c)) (cap_cont ha).continuousOn
    rw [cap_zero ha] at this
    exact this.trans (image_subset_range _ _)
  have hr := hr' c
  have hm : ∀ u : ℝ≥0, min u (a.cap c) ∈ Icc 0 (a.cap c) := fun u => ⟨zero_le, min_le_right _ _⟩
  set v : ℝ≥0 → ℝ := fun u => b (min u (a.cap c)) with hv
  have hvc : Continuous v := hb.comp_continuous (continuous_id.min continuous_const) fun u => hr (hm u)
  have hvt : ∀ t ≤ c, v (a.cap t) = d t := fun t ht => by
    simp only [hv, min_eq_left (cap_mono ha ht), e1, Function.comp_apply]
  have hbw : ∀ x ∈ range a.cap, b x = w x := by
    rintro _ ⟨t, rfl⟩
    exact congrFun (e1.symm.trans e2) t
  refine ⟨v, hvc, ?_, fun t ht => ?_, hvt⟩
  · have := hvt 0 zero_le; rwa [cap_zero ha, h0] at this
  · have h4 := h3 t
    rw [ext_eq ha] at h4
    have hsub : ∀ s, fwdHull s (a.cap t) ⊆ QuantumZipper.H := fun s z hz => hz.1
    have h5 : fwdHull (fun r : ℝ => w r.toNNReal) (a.cap t) = fwdHull (rpath v) (a.cap t) := by
      have hlt : a.cap t < a.cap (c + 1) := cap_strict ha hi (ht.trans_lt (lt_add_one c))
      set v' : ℝ≥0 → ℝ := fun u => b (min u (a.cap (c + 1))) with hv'
      have hvc' : Continuous v' := hb.comp_continuous (continuous_id.min continuous_const) fun u => hr' _ ⟨zero_le, min_le_right _ _⟩
      have e3 : fwdHull (fun r : ℝ => w r.toNNReal) (a.cap t) = fwdHull (rpath v') (a.cap t) := by
        refine InteractingSLE.fwdHull_eq_of_eqOn (a.cap t).coe_nonneg (NNReal.coe_lt_coe.2 hlt) fun r hr1 => ?_
        have h8 : r.toNNReal ≤ a.cap (c + 1) := Real.toNNReal_le_iff_le_coe.2 hr1.2
        simp only [rpath, hv', min_eq_left h8]
        exact (hbw _ (hr' _ ⟨zero_le, h8⟩)).symm
      rw [e3]
      refine YuanCorollary13.fwdHull_eq_of_eqOn_Icc (hvc'.comp continuous_real_toNNReal) (hvc.comp continuous_real_toNNReal) (a.cap t).coe_nonneg fun r hr1 => ?_
      have h8 : r.toNNReal ≤ a.cap t := Real.toNNReal_le_iff_le_coe.2 hr1.2
      show b (min r.toNNReal _) = b (min r.toNNReal _)
      rw [min_eq_left (h8.trans hlt.le), min_eq_left (h8.trans (cap_mono ha ht))]
    rw [← h5]
    have h6 : Kf a t ⊆ QuantumZipper.H := fun z hz => hz.1
    ext z
    have h7 : z ∈ QuantumZipper.H \ Kf a t ↔ z ∈ QuantumZipper.H \ fwdHull (fun r : ℝ => w r.toNNReal) (a.cap t) := by rw [h4]; rfl
    constructor
    · intro hz
      by_contra h8
      exact (h7.2 ⟨h6 hz, h8⟩).2 hz
    · intro hz
      by_contra h8
      exact (h7.1 ⟨hsub _ hz, h8⟩).2 hz

/-- A trace depends on the driver at the times `≥ 0` only. -/
theorem trace_congr {W W' : ℝ → ℝ} {η : ℝ → ℂ} (hW : Continuous W) (hW' : Continuous W') (h : ∀ r, 0 ≤ r → W r = W' r) (hη : IsLoewnerTrace W η) :
    IsLoewnerTrace W' η :=
  ⟨hη.1, hη.2.1, fun t ht => by
    rw [← hη.2.2 t ht]; exact (YuanCorollary13.fwdHull_eq_of_eqOn_Icc hW hW' ht fun r hr => h r hr.1).symm⟩

/-- **A path up to the time `c` as a trace.** -/
theorem stopped (ha : a.valid) (hi : Function.Injective a.η) {d : ℝ≥0 → ℝ} (hd : a.driven d) (c : ℝ≥0) : ∃ (v : ℝ≥0 → ℝ) (ζ : ℝ → ℂ),
    Fv a c v ∧ IsLoewnerTrace (rpath v) ζ ∧ (∀ r ≤ c, ζ (a.cap r) = a.η r) ∧ ∀ t ≤ c, v (a.cap t) = d t := by
  obtain ⟨v₀, h1, h2, h3, h4⟩ := exists_v_of ha hi hd (c + 1)
  have hcs := cap_strict ha hi
  have hinv : ∀ r, N29_4Fin.inv a (a.cap r) = r := fun r => hcs.injective (cap_inv (t := r) ha le_rfl)
  have hlt : (a.cap c : ℝ) < a.cap (c + 1) := by exact_mod_cast hcs (lt_add_one c)
  have hv₀ : Continuous (rpath v₀) := h1.comp continuous_real_toNNReal
  have hz₀ : rpath v₀ 0 = 0 := by simp [rpath, h2]
  have htr : IsLoewnerTraceLT (rpath v₀) (a.cap (c + 1)) (fun r : ℝ => a.η (N29_4Fin.inv a r.toNNReal)) := by
    refine ⟨?_, ?_, fun q hq hqT => ?_⟩
    · have : N29_4Fin.inv a (0 : ℝ).toNNReal = 0 := by
        have h := hinv 0
        rw [cap_zero ha] at h
        rw [Real.toNNReal_zero]; exact h
      simp only [this]; exact ha.2.1
    · exact (hat_cont (T := c + 1) ha (fun s t h => congrArg a.η (hcs.injective h)) ha.1.continuousOn).mono
        Ico_subset_Icc_self
    · obtain ⟨r, hr, rfl⟩ := exists_time ha (T := c + 1) ⟨hq, hqT.le⟩
      rw [← h3 r hr]
      unfold Kf
      congr 1
      ext z
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨a.cap q, ⟨NNReal.coe_nonneg _, by exact_mod_cast cap_mono ha hq.2⟩, by simp only [Real.toNNReal_coe, hinv]⟩
      · rintro ⟨q, hq, rfl⟩
        obtain ⟨q', hq', rfl⟩ := exists_time ha (T := r) hq
        exact ⟨q', ⟨zero_le, hq'⟩, by simp only [Real.toNNReal_coe, hinv]⟩
  have hext := htr.isLoewnerTrace_ext hv₀ hz₀ (a.cap c).coe_nonneg hlt
  set V := extDrive (rpath v₀) (a.cap c) with hV
  have hVc : Continuous V := continuous_extDrive hv₀
  have hV0 : V 0 = 0 := extDrive_zero hz₀ (a.cap c).coe_nonneg
  have hVe : ∀ r : ℝ, r ≤ a.cap c → V r = rpath v₀ r := fun r hr => extDrive_eq hr
  set v : ℝ≥0 → ℝ := fun r => V r with hv
  have hvc : Continuous v := hVc.comp NNReal.continuous_coe
  have hrv : ∀ r, 0 ≤ r → V r = rpath v r := fun r hr => by
    show V r = V (r.toNNReal : ℝ)
    rw [Real.coe_toNNReal _ hr]
  have hval : ∀ t ≤ c, v (a.cap t) = d t := fun t ht => by
    show V (a.cap t : ℝ) = _
    rw [hVe _ (by exact_mod_cast cap_mono ha ht), ← h4 t (ht.trans (le_add_of_nonneg_right zero_le_one))]
    show v₀ (a.cap t : ℝ).toNNReal = _
    rw [Real.toNNReal_coe]
  refine ⟨v, _, ⟨ha, hi, hvc, by show V _ = 0; rw [NNReal.coe_zero, hV0], fun t ht => ?_, fun t ht => ?_⟩,
    trace_congr hVc (hvc.comp continuous_real_toNNReal) hrv hext, fun r hr => ?_, hval⟩
  · rw [h3 t (ht.trans (le_add_of_nonneg_right zero_le_one))]
    refine YuanCorollary13.fwdHull_eq_of_eqOn_Icc hv₀ (hvc.comp continuous_real_toNNReal) (a.cap t).coe_nonneg fun r hr1 => ?_
    show rpath v₀ r = rpath v r
    rw [← hrv r hr1.1, hVe r (hr1.2.trans (by exact_mod_cast cap_mono ha ht))]
  · rw [hval t ht]; exact N29_8Fin.driven_mem ha hi hd t
  · rw [extTrace_eq (by exact_mod_cast cap_mono ha hr)]
    simp only [Real.toNNReal_coe, hinv]

/-- At a time with the tip in the open half-plane the driver is strictly between the edges. -/
theorem tip_between (ha : a.valid) (hi : Function.Injective a.η) {d : ℝ≥0 → ℝ} (hd : a.driven d) {t : ℝ≥0} (h : a.η t ∈ QuantumZipper.H) :
    a.edge .left t < d t ∧ d t < a.edge .right t := by
  have hm := N29_8Fin.driven_mem ha hi hd t
  have h1 := N29_8Fin.tip_eq ha hi hd t
  have key : ∀ s : Side, d t ≠ a.edge s t := fun s e => by
    rw [e, N29_8Fin.Fi_edge ha] at h1
    rw [← h1] at h
    have h2 : (0 : ℝ) < Complex.im ((a.edge s t : ℝ) : ℂ) := h
    rw [Complex.ofReal_im] at h2
    exact lt_irrefl _ h2
  exact ⟨lt_of_le_of_ne hm.1 (key .left).symm, lt_of_le_of_ne hm.2 (key .right)⟩

open InteractingSLE.MartChar.RealFlow IGBlueprint.Lib.ExtYu.Scene in
/-- The images of the two sides of `0` are the edges. -/
theorem lft_rgt {c : ℝ≥0} {v : ℝ≥0 → ℝ} (h : Fv a c v) {t : ℝ≥0} (ht : t ≤ c) :
    lft (rpath v) (a.cap t) = a.edge .left t - v (a.cap t) ∧ rgt (rpath v) (a.cap t) = a.edge .right t - v (a.cap t) := by
  have h1 := (h.drv ht).edge_eq (s := .left) le_rfl
  have h2 := (h.drv ht).edge_eq (s := .right) le_rfl
  simp only [Side.sign, neg_mul, one_mul] at h1 h2
  have e : rpath v (a.cap t : ℝ) = v (a.cap t) := by simp [rpath]
  unfold lft rgt
  rw [e, ← h1, ← h2]
  exact ⟨by ring, rfl⟩

end CriticalFK.P466
