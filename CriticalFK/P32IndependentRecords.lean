import CriticalFK.P32CauchyProcess
import CriticalFK.P32AffineRanges

/-! Independent Cauchy record sets inherit avoidance from their ladder ranges. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P32.IndependentRecords
open MoT.Lev MoT.Pf.S02_B6
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Y : ℝ≥0 → Ω → ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0} {𝓕 : Filtration ℝ≥0 mΩ}

def timeCode (x : ℝ≥0 → ℝ) (v : ℝ≥0) : ℝ := (Th (1 / 2) (MoT.S32L1A.nxt x) v : ℝ)

lemma measurable_timeCode : Measurable timeCode := Measurable.of_eval fun v =>
  ((measurable_Th (1 / 2) v).comp MoT.S32L1A.measurable_nxt).coe_nnreal_real

lemma timeCode_eq (hX : CauchyProcess X P)
    (hℓ : IsLocalTime 𝓕 (fun ω => infSet (path X ω)) X (1 / 2) ℓ P) :
    (fun ω => timeCode (path X ω)) =ᵐ[P] fun ω v => (invR (path ℓ ω) v : ℝ) := by
  filter_upwards [hX.good, CauchyRecords.ae_unbounded hX.levy hX.meas hX.law,
    hℓ.clock, hℓ.gaps (by norm_num), MoT.Pf.S02_B6b.ae_invR_zero hℓ] with ω hx hb hc hg h0
  funext v
  unfold timeCode
  rw [← hx.next_eq hb, HeightClock.Th_eq (by norm_num) hx.isClosed hc hg h0]

lemma heightCode_eq (hX : CauchyProcess X P)
    (hℓ : IsLocalTime 𝓕 (fun ω => infSet (path X ω)) X (1 / 2) ℓ P) :
    (fun ω v => HeightClock.heightCode (1 / 2) v (path X ω)) =ᵐ[P]
      path (HeightClock.height X ℓ) := by
  filter_upwards [hX.good, CauchyRecords.ae_unbounded hX.levy hX.meas hX.law,
    hℓ.clock, hℓ.gaps (by norm_num), MoT.Pf.S02_B6b.ae_invR_zero hℓ] with ω hx hb hc hg h0
  exact funext fun v => HeightClock.heightCode_eq (by norm_num) hx hb hc hg h0 v

lemma heights (hX : CauchyProcess X P) (hY : CauchyProcess Y P)
    (hi : IndepFun (path X) (path Y) P) :
    ∀ᵐ ω ∂P, recordHeights (path X ω) ∩ recordHeights (path Y ω) = {0} := by
  obtain ⟨ℓ, hℓ⟩ := CauchyRecords.exists_half_localTime hX.levy hX.meas hX.law hX.avoids
  obtain ⟨k, hk⟩ := CauchyRecords.exists_half_localTime hY.levy hY.meas hY.law hY.avoids
  obtain ⟨c, hc, hH⟩ := HeightClock.height_stableSub hX.levy hX.meas hX.law hℓ
  obtain ⟨d, hd, hK⟩ := HeightClock.height_stableSub hY.levy hY.meas hY.law hk
  have hm : Measurable (fun x v => HeightClock.heightCode (1 / 2) v x) :=
    Measurable.of_eval fun v => HeightClock.measurable_heightCode _ v
  have hi' := (hi.comp hm hm).congr (heightCode_eq hX hℓ) (heightCode_eq hY hk)
  filter_upwards [half_ranges_intersection hc hd hH hK hi', hX.good, hY.good,
    hℓ.range, hk.range] with ω hh hx hy hr hs
  rwa [hx.height_range hr, hy.height_range hs]

lemma times_affine (hX : CauchyProcess X P) (hY : CauchyProcess Y P)
    (hi : IndepFun (path X) (path Y) P) (a b : ℝ) (e f : Bool) :
    ∀ᵐ ω ∂P, ∀ s ∈ recordTimes (path X ω), ∀ t ∈ recordTimes (path Y ω),
      a + (if e then -(s : ℝ) else s) = b + (if f then -(t : ℝ) else t) →
      a + (if e then -(s : ℝ) else s) = a ∧
      b + (if f then -(t : ℝ) else t) = b := by
  obtain ⟨ℓ, hℓ⟩ := CauchyRecords.exists_half_localTime hX.levy hX.meas hX.law hX.avoids
  obtain ⟨k, hk⟩ := CauchyRecords.exists_half_localTime hY.levy hY.meas hY.law hY.avoids
  have hi' := (hi.comp measurable_timeCode measurable_timeCode).congr
    (timeCode_eq hX hℓ) (timeCode_eq hY hk)
  filter_upwards [half_ranges_affine (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
    hℓ.sub hk.sub hi' a b e f, hX.good, hY.good, hℓ.range, hk.range]
    with ω hh hx hy hr hs s hS t hT he
  have hS' : (s : ℝ) ∈ closure (range fun v => (invR (path ℓ ω) v : ℝ)) := by
    rw [RangeLaw.closure_coe, ← hr]
    exact ⟨s, hx.recordTimes_eq ▸ hS, rfl⟩
  have hT' : (t : ℝ) ∈ closure (range fun v => (invR (path k ω) v : ℝ)) := by
    rw [RangeLaw.closure_coe, ← hs]
    exact ⟨t, hy.recordTimes_eq ▸ hT, rfl⟩
  have h := hh ⟨⟨s, hS', rfl⟩, ⟨t, hT', he.symm⟩⟩
  exact ⟨h.1, he ▸ h.2⟩

#print axioms heights
#print axioms times_affine
end CriticalFK.P32.IndependentRecords
