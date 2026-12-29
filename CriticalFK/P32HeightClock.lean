import CriticalFK.P32RecordTimeLaw
import MoT.S15A1A

/-! Reading the ladder clock and its heights measurably from a Cauchy path. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P32.HeightClock
open MoT.Lev MoT.Pf.S02_B6

lemma invR_scale {ℓ : ℝ≥0 → ℝ≥0} (ht : Tendsto ℓ atTop atTop)
    {a c : ℝ≥0} (ha : 0 < a) (hc : 0 < c) (v : ℝ≥0) :
    invR (fun t => a * ℓ (c * t)) v = c⁻¹ * invR ℓ (v / a) := by
  have ht' : Tendsto (fun t => a * ℓ (c * t)) atTop atTop :=
    (ht.comp (tendsto_id.const_mul_atTop hc)).const_mul_atTop ha
  apply le_antisymm
  · rw [le_inv_mul_iff₀ hc]
    refine le_csInf (ht.eventually_gt_atTop (v / a)).exists fun t ht => ?_
    have hv : v < a * ℓ t := (div_lt_iff₀ ha).1 ht |>.trans_eq (mul_comm _ _)
    have hmem : v < a * ℓ (c * (c⁻¹ * t)) := by rwa [mul_inv_cancel_left₀ hc.ne']
    have hh : invR (fun u => a * ℓ (c * u)) v ≤ c⁻¹ * t :=
      csInf_le (OrderBot.bddBelow _) hmem
    exact (mul_le_mul_of_nonneg_left hh zero_le).trans_eq (mul_inv_cancel_left₀ hc.ne' t)
  · refine le_csInf (ht'.eventually_gt_atTop v).exists fun t ht => ?_
    rw [inv_mul_le_iff₀ hc]
    change v < a * ℓ (c * t) at ht
    have hv : v / a < ℓ (c * t) := (div_lt_iff₀ ha).2 (by simpa only [mul_comm] using ht)
    exact csInf_le (OrderBot.bddBelow _) hv

lemma clock_scale {F : Set ℝ≥0} {ℓ : ℝ≥0 → ℝ≥0} (h : IsClock F ℓ)
    {a c : ℝ≥0} (ha : 0 < a) (hc : 0 < c) :
    IsClock ((fun t => c * t) ⁻¹' F) (fun t => a * ℓ (c * t)) := by
  refine ⟨continuous_const.mul (h.cont.comp (continuous_const.mul continuous_id)),
    fun s t hst => mul_le_mul_of_nonneg_left (h.mono (mul_le_mul_of_nonneg_left hst zero_le)) zero_le,
    by simp [h.zero], (h.top.comp (tendsto_id.const_mul_atTop hc)).const_mul_atTop ha, ?_⟩
  intro t
  rw [mem_preimage, h.supp]
  constructor
  · intro ht ε hε
    have hh := ht (c * ε) (mul_pos hc hε)
    simpa only [mul_tsub, mul_add] using mul_lt_mul_of_pos_left hh ha
  · intro ht ε hε
    have hh := ht (c⁻¹ * ε) (mul_pos (inv_pos.2 hc) hε)
    have hh' := lt_of_mul_lt_mul_left hh ha.le
    simpa only [mul_tsub, mul_add, mul_inv_cancel_left₀ hc.ne'] using hh'

lemma Th_eq {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1)
    {F : Set ℝ≥0} {ℓ : ℝ≥0 → ℝ≥0} (hF : IsClosed F)
    (hℓ : IsClock F ℓ) (hg : GapClock β F ℓ) (h0 : invR ℓ 0 = 0) :
    Th β (next F) = invR ℓ := by
  have hr := (Clk.of_isClock hℓ).closure_range_invR hℓ hF
  have hn := nice_of hβ (MoT.Pf.S02_B6b.path_invR hℓ h0) (fun m => by
    rw [hr, MoT.Pf.S02_B6b.invR_invR hℓ]
    exact tendsto_count hβ hg (d m))
  rw [hr] at hn
  exact hn.2

def heightCode (β : ℝ) (v : ℝ≥0) (x : ℝ≥0 → ℝ) : ℝ :=
  -ev x (Th β (MoT.S32L1A.nxt x) v)

lemma measurable_heightCode (β : ℝ) (v : ℝ≥0) : Measurable (heightCode β v) :=
  (measurable_ev.comp (measurable_id.prodMk
    ((measurable_Th β v).comp MoT.S32L1A.measurable_nxt))).neg

lemma heightCode_eq {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1)
    {x : ℝ≥0 → ℝ} {ℓ : ℝ≥0 → ℝ≥0} (hx : RecordPath.Good x)
    (hb : ¬ BddAbove (infSet x)) (hc : IsClock (infSet x) ℓ)
    (hg : GapClock β (infSet x) ℓ) (h0 : invR ℓ 0 = 0) (v : ℝ≥0) :
    heightCode β v x = -x (invR ℓ v) := by
  unfold heightCode
  rw [← hx.next_eq hb, Th_eq hβ hx.isClosed hc hg h0,
    ev_eq (hx.right _)]

#print axioms Th_eq
#print axioms heightCode_eq
end CriticalFK.P32.HeightClock
