import CriticalFK.P594Gaps
import CriticalFK.P594Cut
import CriticalFK.P594Topology
import CriticalFK.P191MarkedBundle
import CriticalFK.P190Reservoir
import CriticalFK.P71Disks

/-! P594: the map with exactly n+1 edges against the map of random size, with one hole
integrated out. An identity for every size, without a limit. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P594
open I01

instance marks_sfinite : SFinite mosaicMarkLaw := by
  have : IsProbabilityMeasure seedLaw := ⟨by simp [seedLaw]⟩
  have : IsProbabilityMeasure seedsLaw := by unfold seedsLaw; infer_instance
  unfold mosaicMarkLaw
  infer_instance

def sizeSet (n : ℕ) : Set PalmSample := {w | w.1 = n}

theorem measurableSet_size (n : ℕ) : MeasurableSet (sizeSet n) :=
  (P191.measurable_sigma_out (fun w : PalmSample => w.1) fun _ => measurable_const)
    (measurableSet_singleton n)

theorem palmSource_restrict (n : ℕ) : palmSource.restrict (sizeSet n) =
    ((finiteLaw n).prod Measure.count).map (Sigma.mk n) := by
  have hn := measurableSet_size n
  have hs : ∀ (k : ℕ) (A : Set PalmSample), MeasurableSet A →
      (((finiteLaw k).prod Measure.count).map (Sigma.mk k) : Measure PalmSample) (A ∩ sizeSet n) =
        if k = n then (((finiteLaw k).prod Measure.count).map (Sigma.mk k) : Measure PalmSample) A
          else 0 := by
    intro k A hA
    rw [Measure.map_apply (P191.measurable_sigma_in k) (hA.inter hn),
      Measure.map_apply (P191.measurable_sigma_in k) hA]
    split_ifs with hk
    · congr 1
      ext z
      exact and_iff_left hk
    · rw [show (Sigma.mk k) ⁻¹' (A ∩ sizeSet n) = ∅ from
        Set.eq_empty_of_forall_notMem fun z hz => hk hz.2, measure_empty]
  ext A hA
  rw [Measure.restrict_apply hA, palmSource, Measure.sum_apply _ (hA.inter hn),
    tsum_eq_single n (fun k hk => by rw [hs k A hA, ite_eq_right hk]), hs n A hA, ite_eq_left rfl]

/-- The exact law is the law of random size on the event of this size. -/
theorem exact_eq {n : ℕ} {P : ℝ} (h0 : pairLaw P (sizeSet n) ≠ 0)
    (h1 : pairLaw P (sizeSet n) ≠ ⊤) :
    exactPalmLaw n P = (pairLaw P (sizeSet n))⁻¹ • (pairLaw P).restrict (sizeSet n) := by
  have hn := measurableSet_size n
  let μ : Measure PalmSample := ((finiteLaw n).prod Measure.count).map (Sigma.mk n)
  let Z := ∫⁻ w, palmWeight P w ∂palmSource
  let Y := ∫⁻ w, palmWeight P w ∂μ
  have hr : (pairLaw P).restrict (sizeSet n) = Z⁻¹ • μ.withDensity (palmWeight P) := by
    rw [pairLaw, S15.weightedPrototype, Measure.restrict_smul, restrict_withDensity hn,
      palmSource_restrict]
  have hm : pairLaw P (sizeSet n) = Z⁻¹ * Y := by
    rw [← Measure.restrict_apply_univ, hr, Measure.smul_apply, withDensity_apply _ .univ,
      Measure.restrict_univ, smul_eq_mul]
  have hz : Z⁻¹ ≠ 0 := fun h => h0 (by rw [hm, h, zero_mul])
  have hy : Y ≠ 0 := fun h => h0 (by rw [hm, h, mul_zero])
  have hz' : Z⁻¹ ≠ ⊤ := fun h => h1 (by rw [hm, h, ENNReal.top_mul hy])
  rw [hr, hm, smul_smul, ENNReal.mul_inv (Or.inl hz) (Or.inl hz'), mul_right_comm,
    ENNReal.inv_mul_cancel hz hz', one_mul]
  rfl

theorem exact_prod {n : ℕ} {P : ℝ} [IsFiniteMeasure (pairLaw P)] (h0 : pairLaw P (sizeSet n) ≠ 0)
    (h1 : pairLaw P (sizeSet n) ≠ ⊤) :
    (exactPalmLaw n P).prod mosaicMarkLaw = (pairLaw P (sizeSet n))⁻¹ •
      ((pairLaw P).prod mosaicMarkLaw).restrict (sizeSet n ×ˢ univ) := by
  rw [exact_eq h0 h1, Measure.prod_smul_left, ← Measure.prod_restrict, Measure.restrict_univ]

instance volume_finite (p : ℕ) : IsFiniteMeasure (S03.volumeLaw p) := by
  unfold S03.volumeLaw; infer_instance

/-- Sum over the volumes with prescribed total: one point mass. -/
theorem sum_volume (g : ℕ → ℝ≥0∞) (p V M : ℕ) :
    ∑' v : ℕ, (if V + v = M then g v else 0) * S03.volumeLaw p {(v : ℤ)} =
      g (M - V) * ENNReal.ofReal (S03.volumeMass p ((M : ℤ) - V)) := by
  by_cases h : V ≤ M
  · rw [tsum_eq_single (M - V) (fun v hv => by rw [ite_eq_right (by omega), zero_mul]),
      ite_eq_left (by omega), S03.volumeMass, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    congr 3
    simp [h]
  · rw [P71.volume_parity_of p _ (Or.inl (by omega)), ENNReal.ofReal_zero, mul_zero]
    simp only [ENNReal.tsum_eq_zero]
    exact fun v => by rw [ite_eq_right (by omega), zero_mul]

section Hole
variable {c : FiniteChartCode} {bound : ℕ} {P : ℝ} {r : ∀ b, LocalReading c b}

/-- One hole integrated out, with exactly n+1 edges. -/
theorem exact_hole [IsFiniteMeasure (pairLaw P)] (hb : HoleBorel) (hf : FreshHole) (hP : 1 < P) (hr : ∀ b, Measurable (r b))
    {l : S12.Address} {n : ℕ} (h0 : pairLaw P (sizeSet n) ≠ 0)
    (h1 : pairLaw P (sizeSet n) ≠ ⊤) (g : OutRead c → ℕ → ℝ≥0∞) (hg : ∀ v, Measurable fun o => g o v) :
    ∫⁻ w in holeEvent c bound P l, g (outRead c P r l w) (diskSize l w.1)
        ∂(exactPalmLaw n P).prod mosaicMarkLaw =
      (pairLaw P (sizeSet n))⁻¹ * ∫⁻ w in holeEvent c bound P l,
        g (outRead c P r l w) (2 * (n + 1) - (sphereSize w.1 - diskSize l w.1)) *
          ENNReal.ofReal (S03.volumeMass (diskPerimeter l w.1)
            (((2 * (n + 1) : ℕ) : ℤ) - ((sphereSize w.1 - diskSize l w.1 : ℕ) : ℤ)))
        ∂(pairLaw P).prod mosaicMarkLaw := by
  obtain ⟨b1, b2, -⟩ := hb c bound P r hP hr l
  have hH : MeasurableSet (holeEvent c bound P l) := b1.inter b2
  have hS : MeasurableSet (sizeSet n ×ˢ (univ : Set MosaicMarks)) := (measurableSet_size n).prod .univ
  have f1 := hf.1 l
  obtain ⟨-, f3⟩ := hf.2 c bound P r hP hr l
  rw [exact_prod h0 h1, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
    Measure.restrict_restrict hH, inter_comm, ← Measure.restrict_restrict hS,
    ← lintegral_indicator hS]
  congr 1
  have e := f3 (fun o v => if o.2.2.2 + v = 2 * (n + 1) then g o v else 0) (fun v =>
    Measurable.ite ((measurable_snd.snd.snd.add_const v) (measurableSet_singleton _)) (hg v)
      measurable_const)
  refine Eq.trans (lintegral_congr fun w => ?_) (e.trans (lintegral_congr fun w => ?_))
  · have hs := f1 w.1
    have hi : w ∈ sizeSet n ×ˢ (univ : Set MosaicMarks) ↔
        (outRead c P r l w).2.2.2 + diskSize l w.1 = 2 * (n + 1) := by
      change (w.1.1 = n ∧ True) ↔ sphereSize w.1 - diskSize l w.1 + diskSize l w.1 = _
      rw [Nat.sub_add_cancel hs, sphereSize]
      exact ⟨fun h => by rw [h.1], fun h => ⟨by omega, trivial⟩⟩
    rw [indicator_apply]
    simp only [hi]
  · exact sum_volume _ _ _ _

/-! The weights. -/

def addr (i : ℕ) : S12.Address := Denumerable.ofNat (List ℕ) i

theorem encode_addr (i : ℕ) : Encodable.encode (addr i) = i := Denumerable.encode_ofNat i

/-- No address of the finite set E looks into the disk at a. -/
def Active (E : Finset S12.Address) (a : S12.Address) : Prop := ∀ e ∈ E, ¬ a <+: e

/-- Cutoff of the perimeter of a hole at address number i. -/
def rawCut (c : FiniteChartCode) (E : Finset S12.Address) (m : ℕ) (P : ℝ)
    (w : PalmSample × MosaicMarks) (i : ℕ) : ℝ :=
  if Active E (addr i) ∧ IsHole c P (addr i) w then cutoff m (diskPerimeter (addr i) w.1 / P) else 0

def outCut (c : FiniteChartCode) (E : Finset S12.Address) (m : ℕ) (P : ℝ) (o : OutRead c)
    (i : ℕ) : ℝ :=
  if Active E (addr i) ∧ (o.2.1 (addr i)).1 = true then cutoff m ((o.2.1 (addr i)).2 / P) else 0

def outWeight (c : FiniteChartCode) (E : Finset S12.Address) (m : ℕ) (P : ℝ) (k : ℕ)
    (o : OutRead c) : ℝ :=
  cutoff m (o.2.2.1 / P) * ∏ i ∈ Finset.range k, (1 - outCut c E m P o i)

theorem rawCut_nonneg (E m) (w : PalmSample × MosaicMarks) (i : ℕ) : 0 ≤ rawCut c E m P w i := by
  unfold rawCut; split_ifs; exacts [cutoff_nonneg _ _, le_rfl]

theorem rawCut_le (E m) (w : PalmSample × MosaicMarks) (i : ℕ) : rawCut c E m P w i ≤ 1 := by
  unfold rawCut; split_ifs; exacts [cutoff_le _ _, zero_le_one]

theorem measurable_outWeight (E : Finset S12.Address) (m k : ℕ) :
    Measurable (outWeight c E m P k) := by
  have hc := (cutoff_continuous m).measurable
  have hn : Measurable fun n : ℕ => cutoff m ((n : ℝ) / P) := measurable_of_countable _
  refine (hn.comp measurable_snd.snd.fst).mul (Finset.measurable_fun_prod _ fun i _ =>
    measurable_const.sub ?_)
  have hq : Measurable fun q : Bool × ℕ =>
      if Active E (addr i) ∧ q.1 = true then cutoff m ((q.2 : ℝ) / P) else 0 :=
    measurable_of_countable _
  exact hq.comp ((measurable_pi_apply (addr i)).comp measurable_snd.fst)

/-- On the event of the hole the weight is read outside of it. -/
theorem outWeight_eq {E : Finset S12.Address} {m k : ℕ} (hk : Active E (addr k))
    {w : PalmSample × MosaicMarks} (hw : IsHole c P (addr k) w) :
    outWeight c E m P k (outRead c P r (addr k) w) = firstWeight (rawCut c E m P w) k := by
  unfold outWeight firstWeight
  congr 1
  · rw [rawCut, ite_eq_left ⟨hk, hw⟩]; rfl
  · refine Finset.prod_congr rfl fun i hi => ?_
    have hn : ¬ addr k <+: addr i := fun h => by
      have := encode_prefix h
      rw [encode_addr, encode_addr] at this
      exact absurd (Finset.mem_range.1 hi) (not_lt.2 this)
    simp [outCut, rawCut, outRead, hn]

theorem firstWeight_hole {E : Finset S12.Address} {m k : ℕ} {w : PalmSample × MosaicMarks}
    (hw : ¬ IsHole c P (addr k) w) : firstWeight (rawCut c E m P w) k = 0 := by
  rw [firstWeight, rawCut, ite_eq_right fun h => hw h.2, zero_mul]

/-- The nodes of the finite tree on E. -/
def rawNodes (E : Finset S12.Address) (P : ℝ) (x : PalmSample) : E → Node :=
  fun e => finitePrimary x P (pairAreaUnit P) e

/-- The nodes on E when the hole l is filled so that the sphere gets M triangles. -/
def filledNodes (E : Finset S12.Address) (P : ℝ) (l : S12.Address) (M : ℕ) (x : PalmSample) :
    E → Node := fun e =>
  if Above e l then setArea (ENNReal.ofReal (pairAreaUnit P * ((diskSize e x : ℝ) + M - sphereSize x)))
    (finitePrimary x P (pairAreaUnit P) e) else finitePrimary x P (pairAreaUnit P) e

theorem measurable_refill (l : S12.Address) (v : ℕ) : Measurable fun T : S12.PrimaryInput =>
    refill P l T v := by
  refine measurable_pi_iff.2 fun a => ?_
  unfold refill
  split_ifs with h
  · exact continuous_setArea.measurable.comp
      (((continuous_nodeArea.measurable.comp (measurable_pi_apply a)).add_const _).prodMk
        (measurable_pi_apply a))
  · exact measurable_pi_apply a

/-- The weighted integral of the exact map in terms of the map of random size. -/
theorem exact_weighted [IsFiniteMeasure (pairLaw P)] (hb : HoleBorel) (hf : FreshHole) (hP : 1 < P)
    (hr : ∀ b, Measurable (r b)) {E : Finset S12.Address} {m k n : ℕ} (hk : Active E (addr k))
    (h0 : pairLaw P (sizeSet n) ≠ 0) (h1 : pairLaw P (sizeSet n) ≠ ⊤)
    (f : (E → Node) → ℝ≥0∞) (hfm : Measurable f) (h : LocalPart c → ℝ≥0∞) (hhm : Measurable h) :
    ∫⁻ w in rawChart c bound P, f (rawNodes E P w.1) * h (rawLocal c P r w) *
        ENNReal.ofReal (firstWeight (rawCut c E m P w) k) ∂(exactPalmLaw n P).prod mosaicMarkLaw =
      (pairLaw P (sizeSet n))⁻¹ * ∫⁻ w in rawChart c bound P,
        f (filledNodes E P (addr k) (2 * (n + 1)) w.1) * h (rawLocal c P r w) *
          ENNReal.ofReal (firstWeight (rawCut c E m P w) k) *
          ENNReal.ofReal (S03.volumeMass (diskPerimeter (addr k) w.1)
            (((2 * (n + 1) : ℕ) : ℤ) - ((sphereSize w.1 - diskSize (addr k) w.1 : ℕ) : ℤ)))
        ∂(pairLaw P).prod mosaicMarkLaw := by
  obtain ⟨b1, b2, -⟩ := hb c bound P r hP hr (addr k)
  have f1 := hf.1 (addr k)
  obtain ⟨f2, -⟩ := hf.2 c bound P r hP hr (addr k)
  have key : ∀ {μ : Measure (PalmSample × MosaicMarks)} (F : PalmSample × MosaicMarks → ℝ≥0∞),
      (∀ w, ¬ IsHole c P (addr k) w → F w = 0) →
        ∫⁻ w in rawChart c bound P, F w ∂μ = ∫⁻ w in holeEvent c bound P (addr k), F w ∂μ := by
    intro μ F hF
    rw [holeEvent, inter_comm, ← Measure.restrict_restrict b2, ← lintegral_indicator b2]
    refine lintegral_congr fun w => ?_
    by_cases hw : IsHole c P (addr k) w
    · rw [indicator_of_mem (by exact hw)]
    · rw [indicator_of_notMem (by exact hw), hF w hw]
  rw [key _ fun w hw => by rw [firstWeight_hole hw]; simp,
    key _ fun w hw => by rw [firstWeight_hole hw]; simp]
  have hH : MeasurableSet (holeEvent c bound P (addr k)) := b1.inter b2
  have e := exact_hole hb hf (bound := bound) (l := addr k) hP hr h0 h1
    (fun o v => f (fun e => refill P (addr k) o.1.1 v e) * h o.1.2 *
      ENNReal.ofReal (outWeight c E m P k o)) (fun v => by
    refine ((hfm.comp (measurable_pi_iff.2 fun e => ?_)).mul (hhm.comp measurable_fst.snd)).mul
      (measurable_outWeight E m k).ennreal_ofReal
    exact (measurable_pi_apply e.val).comp ((measurable_refill _ v).comp measurable_fst.fst))
  refine Eq.trans (setLIntegral_congr_fun hH fun w hw => ?_)
    (e.trans (congrArg _ (setLIntegral_congr_fun hH fun w hw => ?_)))
  · have hn : rawNodes E P w.1 = fun e : E => refill P (addr k) (outTree P (addr k) w.1)
        (diskSize (addr k) w.1) e := by
      funext e
      exact (refill_self (hk e e.2) (f2 w hw e)).symm
    simp only [outWeight_eq hk hw.2, hn]
    rfl
  · simp only [outWeight_eq hk hw.2]
    by_cases hv : sphereSize w.1 - diskSize (addr k) w.1 ≤ 2 * (n + 1)
    · have hn : filledNodes E P (addr k) (2 * (n + 1)) w.1 = fun e : E =>
          refill P (addr k) (outTree P (addr k) w.1)
            (2 * (n + 1) - (sphereSize w.1 - diskSize (addr k) w.1)) e := by
        funext e
        rw [refill_out (hk e e.2) (f2 w hw e), filledNodes]
        have : ((2 * (n + 1) - (sphereSize w.1 - diskSize (addr k) w.1) : ℕ) : ℝ) =
            ((2 * (n + 1) : ℕ) : ℝ) - ((sphereSize w.1 : ℝ) - diskSize (addr k) w.1) := by
          rw [Nat.cast_sub hv, Nat.cast_sub (f1 w.1)]
        rw [this]
        congr 4
        ring
      rw [hn]
      rfl
    · rw [P71.volume_parity_of _ _ (Or.inl (by omega)), ENNReal.ofReal_zero, mul_zero, mul_zero]

end Hole
end CriticalFK.P594
