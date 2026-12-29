import CriticalFK.P467Nrm
import CriticalFK.P467Good
import CriticalFK.P467Mark
import CriticalFK.P280Density
import CriticalFK.P430Palm
import Mathlib.Probability.Kernel.Representation
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! P467, part 6: the beads of the weights 2 and 3 given their two lengths, `kb W p`; `rho W` is the law of the lengths (infinite). The chains `D_1` in canonical order:
given all lengths the beads are independent with the laws `kb 3` (`D1_ci`). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P467
open S41

/-- The two weights. -/
def W23 (W : ℝ) : Prop := W = 2 ∨ W = 3

theorem len_kernel {W : ℝ} (hW : W23 W) : IsLengthKernel (beadLaw 2 W) (sideLens 2) (beadAt 2 W) := by
  rcases hW with rfl | rfl
  · exact (P280.Q3_density_of (fun _ => 2) (Or.inl rfl) 2 P291.near_two).2.2.2
  · have := (P280.Q3_density_of beadWeight (Or.inr rfl) 2 P291.near_two).2.2.2
    rwa [show beadWeight 2 = 3 by norm_num [beadWeight]] at this

theorem ae_G {W : ℝ} (hW : W23 W) : ∀ᵐ h ∂beadLaw 2 W, h ∈ G0 := by
  rcases hW with rfl | rfl
  exacts [ae_G2, ae_G3]

def ms (W : ℝ) (p : ℝ × ℝ) : ℝ≥0∞ := beadAt 2 W p univ
def rho (W : ℝ) : Measure (ℝ × ℝ) := (volume.restrict quadrant).withDensity (ms W)

theorem measurable_at (W : ℝ) : Measurable (beadAt 2 W) := by
  unfold beadAt; split_ifs with H
  · exact H.choose_spec.1
  · exact measurable_const

theorem measurable_ms (W : ℝ) : Measurable (ms W) := (Measure.measurable_coe MeasurableSet.univ).comp (measurable_at W)

/-- **The bead with given lengths** (a class for almost every pair). -/
def kb (W : ℝ) : Kernel (ℝ × ℝ) HField where
  toFun p := if 0 < ms W p ∧ ms W p < ⊤ then (ms W p)⁻¹ • beadAt 2 W p else Measure.dirac 0
  measurable' := by
    refine Measurable.ite ((measurableSet_lt measurable_const (measurable_ms W)).inter (measurableSet_lt (measurable_ms W) measurable_const)) ?_ measurable_const
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    simp only [Measure.smul_apply, smul_eq_mul]
    exact (measurable_ms W).inv.mul ((Measure.measurable_coe hB).comp (measurable_at W))

theorem kb_apply (W : ℝ) (p : ℝ × ℝ) : kb W p = if 0 < ms W p ∧ ms W p < ⊤ then (ms W p)⁻¹ • beadAt 2 W p else Measure.dirac 0 := rfl

instance (W : ℝ) : IsMarkovKernel (kb W) := ⟨fun p => by
  rw [kb_apply]; split_ifs with h
  · exact ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.inv_mul_cancel h.1.ne' h.2.ne⟩
  · infer_instance⟩

theorem ms_fin {W : ℝ} (hW : W23 W) : ∀ᵐ p ∂volume.restrict quadrant, ms W p < ⊤ :=
  (len_kernel hW).2.1.mono fun p hp => by have := hp.1; exact measure_lt_top _ _

theorem ae_rho_of {W : ℝ} {P : ℝ × ℝ → Prop} (h : ∀ᵐ p ∂volume.restrict quadrant, P p) : ∀ᵐ p ∂rho W, P p :=
  (withDensity_absolutelyContinuous _ _).ae_le h

theorem ae_ms {W : ℝ} (hW : W23 W) : ∀ᵐ p ∂rho W, p ∈ quadrant ∧ 0 < ms W p ∧ ms W p < ⊤ := by
  have h1 : ∀ᵐ p ∂rho W, p ∈ quadrant := ae_rho_of (ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi))
  have h2 : ∀ᵐ p ∂rho W, 0 < ms W p := by
    refine (ae_withDensity_iff (measurable_ms W)).2 (Eventually.of_forall fun p hp => pos_iff_ne_zero.2 hp)
  filter_upwards [h1, h2, ae_rho_of (ms_fin hW)] with p a b c using ⟨a, b, c⟩

theorem sigma_rho {W : ℝ} (hW : W23 W) : SigmaFinite (rho W) :=
  SigmaFinite.withDensity_of_ne_top ((ms_fin hW).mono fun _ h => h.ne)

theorem kb_eq {W : ℝ} {p : ℝ × ℝ} (h : 0 < ms W p ∧ ms W p < ⊤) (F : HField → ℝ≥0∞) : ∫⁻ x, F x ∂kb W p = (ms W p)⁻¹ * ∫⁻ x, F x ∂beadAt 2 W p := by
  rw [kb_apply, ite_eq_left h, lintegral_smul_measure, smul_eq_mul]

/-- **Disintegration over the lengths.** -/
theorem int_rho {W : ℝ} (hW : W23 W) {F : HField → ℝ≥0∞} (hF : Measurable F) : ∫⁻ h, F h ∂beadLaw 2 W = ∫⁻ p, ∫⁻ x, F x ∂kb W p ∂rho W := by
  have hk := len_kernel hW
  have h1 : ∫⁻ h, F h ∂beadLaw 2 W = ∫⁻ p in quadrant, ∫⁻ x, F x ∂beadAt 2 W p := by
    conv_lhs => rw [hk.2.2]
    exact Measure.lintegral_bind hk.1.aemeasurable hF.aemeasurable
  have m1 : Measurable fun p => ∫⁻ x, F x ∂kb W p := (Measure.measurable_lintegral hF).comp (kb W).measurable
  rw [h1, rho]
  refine Eq.trans ?_ (lintegral_withDensity_eq_lintegral_mul _ (measurable_ms W) m1).symm
  refine lintegral_congr_ae ((ms_fin hW).mono fun p hp => ?_)
  show _ = ms W p * ∫⁻ x, F x ∂kb W p
  by_cases h0 : 0 < ms W p
  · rw [kb_eq ⟨h0, hp⟩, ← mul_assoc, ENNReal.mul_inv_cancel h0.ne' hp.ne, one_mul]
  · have : beadAt 2 W p = 0 := Measure.measure_univ_eq_zero.1 (le_antisymm (not_lt.1 h0) zero_le)
    show ∫⁻ x, F x ∂beadAt 2 W p = _
    rw [this, show ms W p = 0 from le_antisymm (not_lt.1 h0) zero_le]; simp

theorem ae_kb {W : ℝ} (hW : W23 W) {P : HField → Prop} (h : ∀ᵐ x ∂beadLaw 2 W, P x) : ∀ᵐ p ∂rho W, ∀ᵐ x ∂kb W p, P x := by
  obtain ⟨N, hN, hNm, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have h1 := int_rho hW (measurable_one.indicator hNm)
  rw [lintegral_indicator_one hNm, h0] at h1
  have m1 : Measurable fun p => kb W p N := (kb W).measurable_coe hNm
  simp only [lintegral_indicator_one hNm] at h1
  filter_upwards [(lintegral_eq_zero_iff m1).1 h1.symm] with p hp
  exact measure_mono_null hN hp

theorem ae_sl {W : ℝ} (hW : W23 W) : ∀ᵐ p ∂rho W, ∀ᵐ x ∂kb W p, sideLens 2 x = p := by
  filter_upwards [ae_ms hW, ae_rho_of (len_kernel hW).2.1] with p h1 h2
  rw [kb_apply, ite_eq_left h1.2]
  exact Measure.ae_smul_measure h2.2 _

theorem measurable_sl : Measurable (sideLens 2) := ((P291.measurable_len .left).ennreal_toReal).prodMk (P291.measurable_len .right).ennreal_toReal

/-- The law of the lengths. -/
theorem map_sl {W : ℝ} (hW : W23 W) : (beadLaw 2 W).map (sideLens 2) = rho W := by
  ext B hB
  rw [Measure.map_apply measurable_sl hB, ← lintegral_indicator_one (measurable_sl hB), int_rho hW (measurable_one.indicator (measurable_sl hB)),
    ← lintegral_indicator_one hB]
  refine lintegral_congr_ae ((ae_sl hW).mono fun p hp => ?_)
  refine (lintegral_congr_ae (g := fun _ => B.indicator 1 p) (hp.mono fun x hx => ?_)).trans (by simp)
  show (sideLens 2 ⁻¹' B).indicator 1 x = B.indicator 1 p
  rw [← hx]; rfl

/-- The coordinate of a pair of lengths. -/
def co (s : Side) (p : ℝ × ℝ) : ℝ := s.select p.1 p.2
theorem measurable_co (s : Side) : Measurable (co s) := by cases s; exacts [measurable_fst, measurable_snd]
theorem co_sl (s : Side) (h : HField) : co s (sideLens 2 h) = (len 2 s h).toReal := by cases s <;> rfl
theorem len_co {h : HField} (hh : h ∈ G0) (s : Side) : len 2 s h = ENNReal.ofReal (co s (sideLens 2 h)) := by
  rw [co_sl, ENNReal.ofReal_toReal ((fit hh).2 s).2.ne]
theorem sl_nrm {h : HField} (hh : h ∈ G0) : sideLens 2 (nrm h) = sideLens 2 h := by unfold sideLens; rw [len_nrm hh, len_nrm hh]

/-! ## The bead as a function of the lengths and a uniform variable -/

instance : StandardBorelSpace HField := P430.hstd

def ph (W : ℝ) : (ℝ × ℝ) × I → HField := Function.uncurry (Kernel.exists_measurable_map_eq_unitInterval (kb W)).choose
theorem measurable_ph (W : ℝ) : Measurable (ph W) := (Kernel.exists_measurable_map_eq_unitInterval (kb W)).choose_spec.1
theorem ph_law (W : ℝ) (p : ℝ × ℝ) : (volume : Measure I).map (fun t => ph W (p, t)) = kb W p := (Kernel.exists_measurable_map_eq_unitInterval (kb W)).choose_spec.2 p

theorem ph_int (W : ℝ) (p : ℝ × ℝ) {F : HField → ℝ≥0∞} (hF : Measurable F) : ∫⁻ t, F (ph W (p, t)) = ∫⁻ x, F x ∂kb W p := by
  rw [← ph_law]
  exact (lintegral_map (g := fun t => ph W (p, t)) hF ((measurable_ph W).comp (measurable_const.prodMk measurable_id))).symm

theorem ph_map {W : ℝ} (hW : W23 W) : ((rho W).prod volume).map (ph W) = beadLaw 2 W := by
  have := sigma_rho hW
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_map hF (measurable_ph W), int_rho hW hF]
  refine (lintegral_prod (fun z => F (ph W z)) (hF.comp (measurable_ph W)).aemeasurable).trans ?_
  exact lintegral_congr fun p => ph_int W p hF

theorem ph_ae {W : ℝ} (hW : W23 W) (s : Side) : ∀ᵐ p ∂rho W, ∀ᵐ t, sideLens 2 (ph W (p, t)) = p ∧ len 2 s (ph W (p, t)) = ENNReal.ofReal (co s p) := by
  filter_upwards [ae_sl hW, ae_kb hW (ae_G hW)] with p h1 h2
  rw [← ph_law] at h1 h2
  have m : AEMeasurable (fun t => ph W (p, t)) (volume : Measure I) := ((measurable_ph W).comp (measurable_const.prodMk measurable_id)).aemeasurable
  filter_upwards [ae_of_ae_map m h1, ae_of_ae_map m h2] with t a b
  exact ⟨a, by rw [len_co b, a]⟩

/-! ## The canonical list of a chain of surfaces -/

/-- **The canonical list of a chain of surfaces**: by decreasing length of the bank `t`, in canonical charts. -/
def can (t : Side) : Chain (Bead 2) → RawChain HField := Quotient.lift (fun r : RawChain (Bead 2) => (cl (fun b => len 2 t (nrmB b)) r).map nrmB)
  fun r s h => by show RawChain.map _ (cl _ r) = RawChain.map _ (cl _ s); rw [cl_same h]

theorem measurable_can (t : Side) : Measurable (can t) := fun B hB =>
  (show MeasurableSet ((fun r : RawChain (Bead 2) => (cl (fun b => len 2 t (nrmB b)) r).map nrmB) ⁻¹' B) from
    ((RawChain.measurable_map measurable_nrmB).comp (measurable_cl ((P291.measurable_len t).comp measurable_nrmB))) hB)

theorem can_plain (t : Side) {r : RawChain HField} (h : ∀ n p, r n = some p → p.2 ∈ G0) : can t (plainBeads 2 r) = (cl (len 2 t) r).map nrm := by
  show (cl (fun b => len 2 t (nrmB b)) (r.map (Bead.of 2))).map nrmB = _
  rw [show cl (fun b => len 2 t (nrmB b)) (r.map (Bead.of 2)) = (cl (len 2 t) r).map (Bead.of 2) from cl_map fun n p hp => len_nrm (h n p hp) t]
  funext k
  show ((cl (len 2 t) r k).map _).map _ = (cl (len 2 t) r k).map _
  cases cl (len 2 t) r k <;> rfl

theorem cl_mem {ℓ : HField → ℝ≥0∞} {r : RawChain HField} (h : ∀ n p, r n = some p → p.2 ∈ G0) {k : ℕ} {q : ℝ × HField} (hq : cl ℓ r k = some q) : q.2 ∈ G0 := by
  obtain ⟨n, p, hp, -, -, rfl⟩ := cl_some hq
  exact h n p hp

/-- Lengths and labels of a list. -/
def lns (r : RawChain HField) : ℕ → Option (ℝ × (ℝ × ℝ)) := r.map (sideLens 2)
theorem measurable_lns : Measurable lns := RawChain.measurable_map measurable_sl

/-- **Given the lengths the beads of `D_1` are independent**, with the laws `kb 3`. -/
theorem D1_ci (t : Side) {H : (ℕ → Option (ℝ × (ℝ × ℝ))) → ℝ≥0∞} (hH : Measurable H) (S : Finset ℕ) {f : ℕ → HField → ℝ≥0∞} (hf : ∀ k, Measurable (f k)) :
    ∫⁻ r, H (lns (can t (plainBeads 2 r))) * ∏ k ∈ S, (can t (plainBeads 2 r) k).elim 1 (fun q => f k q.2) ∂D1 =
      ∫⁻ r, H (lns (can t (plainBeads 2 r))) * ∏ k ∈ S, (can t (plainBeads 2 r) k).elim 1 (fun q => ∫⁻ h, f k (nrm h) ∂kb 3 (sideLens 2 q.2)) ∂D1 := by
  have h3 : W23 3 := Or.inr rfl
  have := sigma_rho h3
  have := P430.sigmaFinite_D3
  have mg : ∀ k, Measurable fun x : HField => ∫⁻ h, f k (nrm h) ∂kb 3 (sideLens 2 x) := fun k =>
    ((Measure.measurable_lintegral ((hf k).comp measurable_nrm)).comp (kb 3).measurable).comp measurable_sl
  have mt : ∀ g : ℕ → HField → ℝ≥0∞, (∀ k, Measurable (g k)) → Measurable fun r : RawChain HField =>
      H (lns (can t (plainBeads 2 r))) * ∏ k ∈ S, (can t (plainBeads 2 r) k).elim 1 fun q => g k q.2 := fun g hg => by
    have m : Measurable fun r : RawChain HField => can t (plainBeads 2 r) := (measurable_can t).comp (measurable_plainBeads 2)
    exact (hH.comp (measurable_lns.comp m)).mul (Finset.measurable_fun_prod _ fun k _ =>
      (S04J0.measurable_elim (1 : ℝ≥0∞) ((hg k).comp measurable_snd)).comp ((measurable_pi_apply k).comp m))
  rw [P430.lintegral_D1 (mt f hf), P430.lintegral_D1 (mt _ mg)]
  refine lintegral_congr fun u => ?_
  have hG : ∀ᵐ r ∂poissonSeq (P430.inten D3), ∀ n p, upTo u r n = some p → p.2 ∈ G0 := by
    have : ∀ᵐ r ∂poissonSeq (P430.inten D3), ∀ n q, r n = some q → q.2 ∈ G0 := S08L.ae_poissonSeq (Measure.quasiMeasurePreserving_snd.ae ae_G3)
    refine this.mono fun r hr n p hp => hr n p ?_
    unfold upTo at hp; split_ifs at hp; exact hp
  have e1 : ∀ᵐ r ∂poissonSeq (P430.inten D3), lns (can t (plainBeads 2 (upTo u r))) = (cl (len 2 t) (upTo u r)).map (sideLens 2) ∧
      ∀ k (g : HField → ℝ≥0∞), (can t (plainBeads 2 (upTo u r)) k).elim 1 (fun q => g q.2) = (cl (len 2 t) (upTo u r) k).elim 1 fun q => g (nrm q.2) := by
    refine hG.mono fun r hr => ?_
    rw [can_plain t hr]
    refine ⟨?_, fun k g => elim_map _ _⟩
    funext k
    show ((cl (len 2 t) (upTo u r) k).map _).map _ = (cl (len 2 t) (upTo u r) k).map _
    cases h : cl (len 2 t) (upTo u r) k with
    | none => rfl
    | some q => simp only [Option.map_some, sl_nrm (cl_mem hr h)]
  have key := chain_marks (measurable_ph 3) (ph_map h3) (P291.measurable_len t) measurable_sl (ph_ae h3 t) u hH S (f := fun k h => f k (nrm h))
    fun k => (hf k).comp measurable_nrm
  refine Eq.trans ?_ (key.trans ?_)
  · refine lintegral_congr_ae (e1.mono fun r hr => ?_)
    show H _ * _ = H _ * _
    rw [hr.1]; exact congrArg _ (Finset.prod_congr rfl fun k _ => hr.2 k (f k))
  · refine lintegral_congr_ae ((e1.and hG).mono fun r hr => ?_)
    show H _ * _ = H _ * _
    rw [hr.1.1]
    refine congrArg _ (Finset.prod_congr rfl fun k _ => ?_)
    rw [hr.1.2 k fun x => ∫⁻ h, f k (nrm h) ∂kb 3 (sideLens 2 x)]
    refine elim_congr fun q hq => ?_
    rw [sl_nrm (cl_mem hr.2 hq)]
    exact ph_int 3 _ ((hf k).comp measurable_nrm)

/-- The same for a single disk. -/
theorem D2_ci (t : Side) {H : (ℕ → Option (ℝ × (ℝ × ℝ))) → ℝ≥0∞} (hH : Measurable H) (S : Finset ℕ) {f : ℕ → HField → ℝ≥0∞} (hf : ∀ k, Measurable (f k)) :
    ∫⁻ x, H (lns (can t (plainBeads 2 (RawChain.single x)))) * ∏ k ∈ S, (can t (plainBeads 2 (RawChain.single x)) k).elim 1 (fun q => f k q.2) ∂D2 =
      ∫⁻ x, H (lns (can t (plainBeads 2 (RawChain.single x)))) * ∏ k ∈ S, (can t (plainBeads 2 (RawChain.single x)) k).elim 1 (fun q =>
        ∫⁻ h, f k (nrm h) ∂kb 2 (sideLens 2 q.2)) ∂D2 := by
  have h2 : W23 2 := Or.inl rfl
  have hs : ∀ x : HField, cl (len 2 t) (RawChain.single x) = RawChain.single x := fun x => cl_of_nb fun k p hk => by
    have hk0 : k = 0 := by by_contra h; simp [RawChain.single, h] at hk
    subst hk0
    refine ⟨?_, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    have hp : p = (0, x) := by simpa [RawChain.single] using hk.symm
    subst hp
    have : before (len 2 t) (RawChain.single x) 0 = 0 := ENNReal.tsum_eq_zero.2 fun j => by
      by_cases h : j = 0 <;> simp [RawChain.single, h]
    rw [this]; rfl
  have hc : ∀ x ∈ G0, can t (plainBeads 2 (RawChain.single x)) = RawChain.single (nrm x) := fun x hx => by
    rw [can_plain t (r := RawChain.single x) fun n p hp => ?_, hs]
    · funext k; by_cases h : k = 0 <;> simp [RawChain.map, RawChain.single, h]
    · by_cases h : n = 0
      · simp [RawChain.single, h] at hp; rw [← hp]; exact hx
      · simp [RawChain.single, h] at hp
  let g : HField → ℝ≥0∞ := fun x => H (lns (RawChain.single x))
  -- only the first factor is there
  have pr : ∀ (x : HField) (a : ℕ → HField → ℝ≥0∞), ∏ k ∈ S, ((RawChain.single x : RawChain HField) k).elim 1 (fun q => a k q.2) = if 0 ∈ S then a 0 x else 1 := fun x a => by
    split_ifs with h
    · rw [Finset.prod_eq_single_of_mem 0 h fun k _ hk => by simp [RawChain.single, hk]]; simp [RawChain.single]
    · exact Finset.prod_eq_one fun k hk => by
        have : k ≠ 0 := fun e => h (e ▸ hk)
        simp [RawChain.single, this]
  have ls : ∀ x, lns (RawChain.single x) = fun k => if k = 0 then some (0, sideLens 2 x) else none := fun x => by
    funext k; by_cases h : k = 0 <;> simp [lns, RawChain.map, RawChain.single, h]
  let Hs : ℝ × ℝ → ℝ≥0∞ := fun p => H fun k => if k = 0 then some (0, p) else none
  have mHs : Measurable Hs := hH.comp (measurable_pi_iff.2 fun k => by
    by_cases h : k = 0
    · simp only [h, ite_true]; exact measurable_some.comp (measurable_const.prodMk measurable_id)
    · simp only [h, ite_false]; exact measurable_const)
  have mf : Measurable fun x : HField => f 0 (nrm x) := (hf 0).comp measurable_nrm
  have mg : Measurable fun x : HField => ∫⁻ h, f 0 (nrm h) ∂kb 2 (sideLens 2 x) :=
    ((Measure.measurable_lintegral mf).comp (kb 2).measurable).comp measurable_sl
  have key : ∫⁻ x, Hs (sideLens 2 x) * (if 0 ∈ S then f 0 (nrm x) else 1) ∂D2 =
      ∫⁻ x, Hs (sideLens 2 x) * (if 0 ∈ S then ∫⁻ h, f 0 (nrm h) ∂kb 2 (sideLens 2 x) else 1) ∂D2 := by
    split_ifs with h0
    · refine (int_rho h2 (F := fun x => Hs (sideLens 2 x) * f 0 (nrm x)) ((mHs.comp measurable_sl).mul mf)).trans (Eq.trans ?_
        (int_rho h2 (F := fun x => Hs (sideLens 2 x) * ∫⁻ h, f 0 (nrm h) ∂kb 2 (sideLens 2 x)) ((mHs.comp measurable_sl).mul mg)).symm)
      refine lintegral_congr_ae ((ae_sl h2).mono fun p hp => ?_)
      refine (lintegral_congr_ae (g := fun x => Hs p * f 0 (nrm x)) (hp.mono fun x hx => by simp only [hx])).trans ?_
      refine Eq.trans ?_ (lintegral_congr_ae (g := fun x => Hs p * ∫⁻ h, f 0 (nrm h) ∂kb 2 p) (hp.mono fun x hx => by simp only [hx])).symm
      rw [lintegral_const_mul _ mf, lintegral_const, measure_univ, mul_one]
    · rfl
  refine Eq.trans ?_ (key.trans ?_)
  · refine lintegral_congr_ae (ae_G2.mono fun x hx => ?_)
    simp only [hc x hx, pr, ls, sl_nrm hx]; rfl
  · refine lintegral_congr_ae (ae_G2.mono fun x hx => ?_)
    simp only [hc x hx, ls, sl_nrm hx]
    rw [pr (nrm x) fun k y => ∫⁻ h, f k (nrm h) ∂kb 2 (sideLens 2 y), sl_nrm hx]

end CriticalFK.P467
