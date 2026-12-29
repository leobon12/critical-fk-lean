import CriticalFK.P348First

/-! P348: along the chain of scales the states and noises read the field of the big disk: the field at scale j, the circle averages around
the places of a scale, and the trials. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P348
open MoT.S03S2 S10 S15 IGBlueprint.Lib.N76_1Fin IGBlueprint.Lib.N76_1CirclePatch

theorem aff_aff (z v : ℂ) (r s : ℝ) : aff z r ∘ aff v s = aff (aff z r v) (r * s) := by
  funext y; simp only [Function.comp, aff]; push_cast; ring

namespace Cl
variable {e : Env} (c : Cl e) {V : Type*} [MeasurableSpace V] (C : Ch e V) {M' : ℝ → ℝ} {mm : ℝ} {δ : ℝ≥0∞}

theorem subj (j : ℕ) : S01.diskWindow c.z (rr c.M j * e.ϱ) ≤ Dk c.Rb := fun y hy => mem_Dk.2 (by
  have h1 : dist y c.z < rr c.M j * e.ϱ := hy
  have h2 : rr c.M j ≤ 1 := by rw [← rr_zero c.M]; exact rr_anti c.hM2 (Nat.zero_le j)
  rw [dist_eq_norm] at h1
  have h3 : ‖y‖ ≤ ‖y - c.z‖ + ‖c.z‖ := by simpa using norm_add_le (y - c.z) c.z
  have h4 : rr c.M j * e.ϱ ≤ e.ϱ := by nlinarith [e.hϱ]
  linarith [c.sub])

/-- The states and noises of a sample. -/
abbrev q (s : Om c.Rb) (j : ℕ) : e.Q := C.orb (c.q0 s.1) (e.zz (c.X s)) j
abbrev zn (s : Om c.Rb) (j : ℕ) : e.Z := e.zz (c.X s) j

theorem q_succ (s : Om c.Rb) (j : ℕ) : c.q C s (j + 1) = C.nx j (c.q C s j) (c.zn s j) := rfl

theorem step_field (j : ℕ) {h : Fld (Dk c.Rb)} {k k' : Fld e.D} (hk : MoT.S03F1.comp e.D (aff c.z (rr c.M j)) h = k + k') :
    MoT.S03F1.comp e.D (aff c.z (rr c.M (j + 1))) h = MoT.S03F1.comp e.D (aff 0 (1 / e.m)) (k + e.w k') + e.i k' := by
  have hs := e.patch.split k'
  have h1 : aff c.z (rr c.M (j + 1)) = aff c.z (rr c.M j) ∘ aff 0 (1 / e.m) := by
    rw [aff_aff, rr_succ, c.hM]; congr 1; simp [aff]
  rw [h1, ← comp_comp (c.confj j) e.conf, hk, comp_add' e.conf, comp_add' e.conf, hs, add_assoc]

/-- **The field at scale j** is the coarse field of the state plus the field of the sample seen from scale j on. -/
theorem field_eq (s : Om c.Rb) (j : ℕ) :
    MoT.S03F1.comp e.D (aff c.z (rr c.M j)) s.1.1 = (c.q C s j).2.1 + (c.Xj j s).1.1 ∧
    MoT.S03F1.comp e.D (aff c.z (rr c.M j)) s.1.2 = (c.q C s j).2.2 + (c.Xj j s).1.2 := by
  induction j with
  | zero =>
    have h1 := c.patch.split s.1.1; have h2 := c.patch.split s.1.2
    rw [rr_zero]
    exact ⟨h1, h2⟩
  | succ j ih =>
    have h0 : c.Xj (j + 1) s = e.tl (c.Xj j s) := Function.iterate_succ_apply' _ _ _
    rw [h0]
    exact ⟨c.step_field j ih.1, c.step_field j ih.2⟩

/-- What holds for almost every sample. -/
structure Fine (s : Om c.Rb) : Prop where
  ch : ChartGood s.1.1
  h0 : Ch.HInv 0 (c.q0 s.1)
  hz : ∀ j, Ch.HarmZ (c.zn s j)
  cw1 : ∀ j, MoT.S03F1.comp C.U (aff (C.vc j) 1) (e.w (c.Xj j s).1.1) = MoT.S03F1.comp C.U (aff (C.vc j) 1) (c.Xj j s).1.1
  cw2 : ∀ j, MoT.S03F1.comp C.U (aff (C.vc j) 1) (e.w (c.Xj j s).1.2) = MoT.S03F1.comp C.U (aff (C.vc j) 1) (c.Xj j s).1.2
  chj : ∀ j, ChartGood (c.Xj j s).1.1
  ci : ∀ j, ∀ v ∈ C.Vs j, quantumCircle (e.w (c.Xj j s).1.1) v e.Ro = quantumCircle (c.Xj j s).1.1 v e.Ro

variable {C}

/-- The first coarse parts are harmonic. -/
theorem ini_harm : ∀ᵐ p ∂(S01.diskLaw 0 c.Rb).prod (S01.diskLaw 0 c.Rb), Ch.HInv 0 (c.q0 p) := by
  have hP := P53.disk_probability 0 c.hRb
  have h1 := c.patch.harm
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1, Measure.quasiMeasurePreserving_snd.ae h1] with p ⟨g, hg, hr, hY⟩ ⟨g', hg', hr', hY'⟩
  have hn0 : ‖(0 : ℂ)‖ ≤ e.κ := by rw [norm_zero]; linarith [e.hκ]
  have y1 := c.patch.Y0 (c.w p.1); have y2 := c.patch.Y0 (c.w p.2)
  refine ⟨by change (0 : ℝ) ≤ 2 * _ + 2 * _; positivity, g, g', hg, hg', Prod.ext hr hr', ?_, fun v hv => ?_⟩
  · change g 0 = 2 * e.T * ((0 : ℕ) : ℝ) - -c.a₀ (c.w p.1)
    unfold a₀
    rw [hr, circle_reg hg e.unit_mem]; simp
  · change |g v - g 0| ≤ 2 * c.Y (c.w p.1) + 2 * c.Y (c.w p.2) ∧ |g' v - g' 0| ≤ 2 * c.Y (c.w p.1) + 2 * c.Y (c.w p.2)
    have b1 := hY v hv; have b2 := hY 0 hn0; have b3 := hY' v hv; have b4 := hY' 0 hn0
    rw [abs_le] at b1 b2 b3 b4
    exact ⟨abs_le.2 ⟨by linarith [b1.1, b2.2], by linarith [b1.2, b2.1]⟩, abs_le.2 ⟨by linarith [b3.1, b4.2], by linarith [b3.2, b4.1]⟩⟩

theorem fine (O : C.Ok M' mm δ) : ∀ᵐ s ∂omLaw c.Rb, c.Fine C s := by
  have hP := P53.disk_probability 0 c.hRb
  have hQ := P53.disk_probability 0 e.hϱ
  have k1 : ∀ {p : Fld e.D → Prop}, (∀ᵐ h ∂S01.diskLaw 0 e.ϱ, p h) → ∀ j, ∀ᵐ s ∂omLaw c.Rb, p (c.Xj j s).1.1 := fun hp j =>
    (c.mp_Xj j).quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae hp))
  have k2 : ∀ {p : Fld e.D → Prop}, (∀ᵐ h ∂S01.diskLaw 0 e.ϱ, p h) → ∀ j, ∀ᵐ s ∂omLaw c.Rb, p (c.Xj j s).1.2 := fun hp j =>
    (c.mp_Xj j).quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae hp))
  have a1 : ∀ᵐ s ∂omLaw c.Rb, ChartGood s.1.1 :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae (disk_chart c.Rb))
  have a2 : ∀ᵐ s ∂omLaw c.Rb, Ch.HInv 0 (c.q0 s.1) := Measure.quasiMeasurePreserving_fst.ae c.ini_harm
  have a3 : ∀ j, ∀ᵐ s ∂omLaw c.Rb, Ch.HarmZ (c.zn s j) := fun j =>
    (mp_hd.comp (c.mp_Xj j)).quasiMeasurePreserving.ae Ch.nu_harm
  have a7 : ∀ j, ∀ᵐ s ∂omLaw c.Rb, ∀ v ∈ C.Vs j, quantumCircle (e.w (c.Xj j s).1.1) v e.Ro = quantumCircle (c.Xj j s).1.1 v e.Ro := fun j =>
    (Finset.eventually_all _).2 fun v hv => k1 (e.circle_w ((O.Vs j).2 v hv)) j
  filter_upwards [a1, a2, ae_all_iff.2 a3, ae_all_iff.2 fun j => k1 (Ch.comp_w O j) j, ae_all_iff.2 fun j => k2 (Ch.comp_w O j) j,
    ae_all_iff.2 fun j => k1 (disk_chart e.ϱ) j, ae_all_iff.2 a7] with s h1 h2 h3 h4 h5 h6 h7
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

variable {c}

theorem Fine.hinv {s : Om c.Rb} (F : c.Fine C s) (j : ℕ) : Ch.HInv j (c.q C s j) := by
  induction j with
  | zero => exact F.h0
  | succ j ih => exact Ch.hinv_det j _ ih (F.hz j)

/-- **Circle averages around the places of scale j** differ from the walk by at most the profile and the noise. -/
theorem Fine.circ (O : C.Ok M' mm δ) (hB : e.B ≤ e.κ) {s : Om c.Rb} (F : c.Fine C s) (j : ℕ) {v : ℂ} (hv : v ∈ C.Vs j) :
    |-(quantumCircle s.1.1 (aff c.z (rr c.M j) v) (rr c.M j * e.Ro) + 2 * Real.log (rr c.M j)) - (c.q C s j).1.x| ≤
      (c.q C s j).1.p + C.Ys (c.zn s) j := by
  obtain ⟨hp, g, g', hg, -, hr, h0, hosc⟩ := F.hinv j
  have hvB := (O.Vs j).2 v hv
  have hd := e.off_mem hvB
  have hj := rr_pos c.hM2 j
  have e1 := circle_comp F.ch hj (c.confj j) hd (domain_aff hj (c.subj j) hd)
  rw [(c.field_eq C s j).1, hr, circle_harm (F.chj j) hg hd, ← F.ci j v hv] at e1
  have e2 : Real.log (rr c.M j) = -(e.T * j) := by
    unfold rr; rw [Real.log_inv, Real.log_pow, e.T_eq, c.hM]; ring
  rw [← e1, e2]
  have b1 := (hosc v (hvB.trans hB)).1
  have b2 : |quantumCircle (e.w (c.Xj j s).1.1) v e.Ro| ≤ C.Ys (c.zn s) j := by
    have h1 : |quantumCircle (e.w (c.Xj j s).1.1) v e.Ro| ≤ ∑ v ∈ C.Vs j, |quantumCircle (e.w (c.Xj j s).1.1) v e.Ro| :=
      Finset.single_le_sum (f := fun v => |quantumCircle (e.w (c.Xj j s).1.1) v e.Ro|) (fun _ _ => abs_nonneg _) hv
    change _ ≤ e.Nf (C.Vs j) (e.w (c.Xj j s).1.1, e.w (c.Xj j s).1.2)
    have y1 := e.patch.Y0 (e.w (c.Xj j s).1.1); have y2 := e.patch.Y0 (e.w (c.Xj j s).1.2)
    have hT' : (0 : ℝ) ≤ e.T := e.T.2
    unfold Env.Nf
    linarith [abs_nonneg (e.a (e.w (c.Xj j s).1.1))]
  rw [abs_le] at b1 b2 ⊢
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]

/-- **The local pair of a trial** is the zoomed pair around the code. -/
theorem Fine.read (O : C.Ok M' mm δ) {s : Om c.Rb} (F : c.Fine C s) (j : ℕ) (i : ℤ) :
    C.read j i (c.q C s j).2 (c.zn s j).1 =
      (shift (MoT.S03F1.comp C.U (aff (aff c.z (rr c.M j) (C.vc j)) (rr c.M j)) s.1.1) (2 * Real.log (rr c.M j) + C.τ i),
        reduceField commonPeriod (MoT.S03F1.comp C.U (aff (aff c.z (rr c.M j) (C.vc j)) (rr c.M j)) s.1.2)) := by
  have hcf := Ch.confU O j
  have e0 : aff (aff c.z (rr c.M j) (C.vc j)) (rr c.M j) = aff c.z (rr c.M j) ∘ aff (C.vc j) 1 := by rw [aff_aff, mul_one]
  have e2 : 2 * Real.log (rr c.M j) + C.τ i = C.τ i - 2 * e.T * j := by
    have : Real.log (rr c.M j) = -(e.T * j) := by unfold rr; rw [Real.log_inv, Real.log_pow, e.T_eq, c.hM]; ring
    rw [this]; ring
  rw [e0, e2, ← comp_comp (c.confj j) hcf, ← comp_comp (c.confj j) hcf, (c.field_eq C s j).1, (c.field_eq C s j).2,
    comp_add' hcf, comp_add' hcf, ← F.cw1 j, ← F.cw2 j, ← comp_add' hcf, ← comp_add' hcf]
  rfl

end Cl
end CriticalFK.P348
