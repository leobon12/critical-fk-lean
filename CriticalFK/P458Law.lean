import CriticalFK.P458Fam
import CriticalFK.P458Rect

/-! P458, part 10: the formulas for a canonical family: the level 1 by the clause `root`, the level `n+2` by the clause `step`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P458
open S42 S41

/-- The sorted list of an ordered chain. -/
def csrt : OChain → LChain := Quotient.lift srt fun _ _ h => srt_congr h

theorem meas_csrt : Measurable csrt := measurable_from_quotient.2 meas_srt

theorem csrt_row {N : Nest} (h : Canonical N) (σ : List ℕ) : csrt (Chain.mk (N.row σ)) = N.row σ :=
  Canon.srt fun k p hp => h.2 σ k p hp

variable {ι : Type} [Fintype ι]

/-- `dx dt` on the starts and the trunk length. -/
abbrev base (ι : Type) [Fintype ι] : Measure ((ι → ℝ) × ℝ) :=
  (volume.restrict (univ.pi fun _ : ι => Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))

theorem base_ae {P : ℝ × ℝ → Prop} (h : ∀ᵐ p ∂volume.restrict quadrant, P p) : ∀ᵐ q ∂base ι, ∀ i, P (q.1 i, q.2) := by
  refine ae_all_iff.2 fun i => ?_
  rw [quad_prod] at h
  have h1 : Measure.QuasiMeasurePreserving (fun x : ι → ℝ => x i) (volume.restrict (univ.pi fun _ : ι => Ioi (0 : ℝ))) (volume.restrict (Ioi (0 : ℝ))) := by
    rw [volume_pi, Measure.restrict_pi_pi]
    exact Measure.quasiMeasurePreserving_eval (fun _ : ι => volume.restrict (Ioi (0 : ℝ))) i
  have h2 : Measure.QuasiMeasurePreserving (Prod.map (fun x : ι → ℝ => x i) id) (base ι) ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    refine ⟨h1.measurable.prodMap measurable_id, ?_⟩
    have : SFinite ((volume.restrict (univ.pi fun _ : ι => Ioi (0 : ℝ))).map fun x : ι → ℝ => x i) := inferInstance
    rw [← Measure.map_prod_map _ _ h1.measurable measurable_id, Measure.map_id]
    exact h1.absolutelyContinuous.prod Measure.AbsolutelyContinuous.rfl
  exact h2.ae h

variable {Ω : Type} [MeasurableSpace Ω] {n1 n3 : ℝ → ℝ → ℝ≥0∞} {c : ℝ} {Q B : ℝ × ℝ → Measure OChain}
  {J : Measure Ω} {a : ι → Ω → ℝ} {T : Ω → ℝ} {N : ι → Ω → Nest}

/-- The starts and the trunk length. -/
def stt (a : ι → Ω → ℝ) (T : Ω → ℝ) (ω : Ω) : (ι → ℝ) × ℝ := (fun i => a i ω, T ω)

/-- The levels up to `n`. -/
def lv (n : ℕ) (a : ι → Ω → ℝ) (T : Ω → ℝ) (N : ι → Ω → Nest) (ω : Ω) : Smp ι := (stt a T ω, fun i => (N i ω).upToLevel n)

theorem aem_stt (F : Family n1 Q B J a T N) : AEMeasurable (stt a T) J := measurable_fst.comp_aemeasurable (fam_sm F)

theorem aem_lv (F : Family n1 Q B J a T N) (n : ℕ) : AEMeasurable (lv n a T N) J := by
  have h : Measurable fun x : Smp ι => ((x.1, fun i => (x.2 i).upToLevel n) : Smp ι) :=
    measurable_fst.prodMk (measurable_pi_iff.2 fun i => (meas_upLevel n).comp ((measurable_pi_apply i).comp measurable_snd))
  exact h.comp_aemeasurable (fam_sm F)

theorem mp1 (H : Masses n1 n3 c) : Measurable fun q : (ι → ℝ) × ℝ => ∏ i, n1 (q.1 i) q.2 := by
  refine Finset.measurable_fun_prod _ fun i _ => ?_
  have h : Measurable fun q : (ι → ℝ) × ℝ => (q.1 i, q.2) := ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
  exact H.meas1.comp h

/-- **The law of the starts is sigma-finite.** -/
theorem sf_stt (H : Masses n1 n3 c) (hQ : IsChainKernel n1 n3 Q) (F : Family n1 Q B J a T N) : SigmaFinite (J.map (stt a T)) := by
  obtain ⟨k, -, h1, hk⟩ := F.root
  have md : Measurable fun q : (ι → ℝ) × ℝ => k * ∏ i, n1 (q.1 i) q.2 := by
    exact measurable_const.mul (mp1 H)
  have e : J.map (stt a T) = (base ι).withDensity fun q => k * ∏ i, n1 (q.1 i) q.2 := by
    ext D hD
    have hp := hQ.prob
    have h2 := hk (D.indicator 1) (fun _ _ => 1) (measurable_one.indicator hD) fun _ => measurable_const
    simp only [Finset.prod_const_one, mul_one, lintegral_one, measure_univ] at h2
    have mi : Measurable fun q : (ι → ℝ) × ℝ => D.indicator (1 : (ι → ℝ) × ℝ → ℝ≥0∞) q * ∏ i, n1 (q.1 i) q.2 :=
      (measurable_one.indicator hD).mul (mp1 H)
    rw [← lintegral_indicator_one hD, lintegral_map' (measurable_one.indicator hD).aemeasurable (aem_stt F), withDensity_apply _ hD,
      ← lintegral_indicator hD]
    refine h2.trans ?_
    rw [← lintegral_prod _ mi.aemeasurable, ← lintegral_const_mul _ mi]
    refine lintegral_congr fun q => ?_
    by_cases hq : q ∈ D
    · rw [indicator_of_mem hq, indicator_of_mem hq, Pi.one_apply, one_mul]
    · rw [indicator_of_notMem hq, indicator_of_notMem hq, zero_mul, mul_zero]
  rw [e]
  refine SigmaFinite.withDensity_of_ne_top ((base_ae (fin1 H)).mono fun q hq => ?_)
  exact ENNReal.mul_ne_top h1.ne (ENNReal.prod_ne_top fun i _ => (hq i).ne)

theorem sf_lv (H : Masses n1 n3 c) (hQ : IsChainKernel n1 n3 Q) (F : Family n1 Q B J a T N) (n : ℕ) : SigmaFinite (J.map (lv n a T N)) := by
  refine SigmaFinite.of_map _ measurable_fst.aemeasurable ?_
  rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (aem_lv F n)]
  exact sf_stt H hQ F

/-! ## Level 1 -/

/-- The test of the chain at the root of the side `i`. -/
def rtest (S : Finset ι) (C : ι → Set LChain) (i : ι) (y : OChain) : ℝ≥0∞ := if i ∈ S then (C i).indicator 1 (csrt y) else 1

omit [Fintype ι] in
theorem meas_rtest (S : Finset ι) {C : ι → Set LChain} (hC : ∀ i, MeasurableSet (C i)) (i : ι) : Measurable (rtest S C i) := by
  unfold rtest; split_ifs
  · exact (measurable_one.indicator (hC i)).comp meas_csrt
  · exact measurable_const

theorem root_formula (hc : ∀ᵐ ω ∂J, ∀ i, Canonical (N i ω)) {k : ℝ≥0∞}
    (hk : ∀ (G : (ι → ℝ) × ℝ → ℝ≥0∞) (F : ι → Chain (ℝ × ℝ) → ℝ≥0∞), Measurable G → (∀ i, Measurable (F i)) →
      ∫⁻ ω, G (fun i => a i ω, T ω) * ∏ i, F i (Chain.mk ((N i ω).row [])) ∂J =
        k * ∫⁻ x in univ.pi fun _ : ι => Ioi (0 : ℝ), ∫⁻ t in Ioi 0, G (x, t) * ∏ i, (n1 (x i) t * ∫⁻ y, F i y ∂Q (x i, t)))
    {D : Set ((ι → ℝ) × ℝ)} (S : Finset ι) {C : ι → Set LChain} (hD : MeasurableSet D) (hC : ∀ i, MeasurableSet (C i)) :
    ∫⁻ ω, D.indicator 1 (stt a T ω) * ∏ i ∈ S, (C i).indicator 1 ((N i ω).row []) ∂J =
      k * ∫⁻ x in univ.pi fun _ : ι => Ioi (0 : ℝ), ∫⁻ t in Ioi 0, D.indicator 1 (x, t) * ∏ i, (n1 (x i) t * ∫⁻ y, rtest S C i y ∂Q (x i, t)) := by
  rw [← hk _ _ (measurable_one.indicator hD) (meas_rtest S hC)]
  refine lintegral_congr_ae (hc.mono fun ω hω => ?_)
  show _ * _ = _ * _
  congr 1
  simp only [rtest, csrt_row (hω _)]
  rw [Finset.prod_ite_mem, Finset.univ_inter]

/-! ## The next level -/

/-- The nodes of the level `n+1`. -/
abbrev Nod (ι : Type) (n : ℕ) := ι × {σ : List ℕ // σ.length = n + 1}

/-- The integral over the chains of the level `n+2`, given the levels before. -/
def nxt (B : ℝ × ℝ → Measure OChain) {n : ℕ} (D : Set (Smp ι)) (S : Finset (Nod ι n)) (C : Nod ι n → Set LChain) (x : Smp ι) : ℝ≥0∞ :=
  D.indicator 1 x * ∏ r ∈ S, (x.2 r.1 r.2.1).elim ((C r).indicator 1 fun _ => none) fun p => ∫⁻ y, (C r).indicator 1 (csrt y) ∂B p.2

omit [Fintype ι] in
theorem meas_nxt (hB : Measurable B) {n : ℕ} {D : Set (Smp ι)} (S : Finset (Nod ι n)) {C : Nod ι n → Set LChain} (hD : MeasurableSet D)
    (hC : ∀ r, MeasurableSet (C r)) : Measurable (nxt B D S C) := by
  refine (measurable_one.indicator hD).mul (Finset.measurable_prod _ fun r _ => ?_)
  refine (S04J0.measurable_elim _ ?_).comp (meas_smp_node r.1 r.2.1)
  exact ((Measure.measurable_lintegral ((measurable_one.indicator (hC r)).comp meas_csrt)).comp hB).comp measurable_snd

theorem step_formula (F : Family n1 Q B J a T N) (hc : ∀ᵐ ω ∂J, ∀ i, Canonical (N i ω)) {n : ℕ} {D : Set (Smp ι)}
    (S : Finset (Nod ι n)) {C : Nod ι n → Set LChain} (hD : MeasurableSet D) (hC : ∀ r, MeasurableSet (C r)) :
    ∫⁻ ω, D.indicator 1 (lv (n + 1) a T N ω) * ∏ r ∈ S, (C r).indicator 1 ((N r.1 ω).row r.2.1) ∂J = ∫⁻ ω, nxt B D S C (lv (n + 1) a T N ω) ∂J := by
  let φ : Nod ι n ↪ ι × List ℕ := ⟨fun r => (r.1, r.2.1), fun r s h => by
    have h : (r.1, r.2.1) = (s.1, s.2.1) := h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext h1 (Subtype.ext h2)⟩
  let f : ι × List ℕ → OChain → ℝ≥0∞ := fun j => if h : j.2.length = n + 1 then fun y => (C (j.1, ⟨j.2, h⟩)).indicator 1 (csrt y) else fun _ => 1
  have hf : ∀ r : Nod ι n, f (φ r) = fun y => (C r).indicator 1 (csrt y) := fun r => dite_eq_left r.2.2
  have mf : ∀ j, Measurable (f j) := fun j => by
    simp only [f]; split_ifs
    · exact (measurable_one.indicator (hC _)).comp meas_csrt
    · exact measurable_const
  let G : Smp ι → ℝ≥0∞ := fun x => D.indicator 1 x * ∏ r ∈ S, (x.2 r.1 r.2.1).elim ((C r).indicator 1 fun _ => none) fun _ => 1
  have mG : Measurable G := (measurable_one.indicator hD).mul (Finset.measurable_prod _ fun r _ =>
    (S04J0.measurable_elim _ measurable_const).comp (meas_smp_node r.1 r.2.1))
  have hst := F.step n (S.map φ) (fun j hj => by
    obtain ⟨r, -, rfl⟩ := Finset.mem_map.1 hj
    exact r.2.2) f G mf mG
  have up : ∀ ω (r : Nod ι n), (lv (n + 1) a T N ω).2 r.1 r.2.1 = N r.1 ω r.2.1 := fun ω r => ite_eq_left r.2.2.le
  simp only [Finset.prod_map, hf] at hst
  refine Eq.trans (lintegral_congr_ae ?_) (hst.trans (lintegral_congr fun ω => ?_))
  · filter_upwards [hc, F.dead] with ω h1 h2
    show _ = (D.indicator 1 (lv (n + 1) a T N ω) * ∏ r ∈ S, ((lv (n + 1) a T N ω).2 r.1 r.2.1).elim ((C r).indicator 1 fun _ => none) fun _ => 1) *
      ∏ r ∈ S, (N r.1 ω r.2.1).elim 1 fun _ => (C r).indicator 1 (csrt (Chain.mk ((N r.1 ω).row r.2.1)))
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [up, csrt_row (h1 r.1)]
    cases h3 : N r.1 ω r.2.1 with
    | some p => simp
    | none =>
      have h4 : (N r.1 ω).row r.2.1 = fun _ => none := funext fun k => h2 r.1 r.2.1 k h3
      rw [h4]; simp
  · show (D.indicator 1 (lv (n + 1) a T N ω) * ∏ r ∈ S, ((lv (n + 1) a T N ω).2 r.1 r.2.1).elim ((C r).indicator 1 fun _ => none) fun _ => 1) *
      ∏ r ∈ S, (N r.1 ω r.2.1).elim 1 (fun p => ∫⁻ y, (C r).indicator 1 (csrt y) ∂B p.2) = _
    rw [mul_assoc, ← Finset.prod_mul_distrib, nxt]
    congr 1
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [up]
    cases N r.1 ω r.2.1 <;> simp

/-! ## How a level is put together -/

/-- The level 1 from the starts and the chains at the root. -/
def glue1 (q : ((ι → ℝ) × ℝ) × (ι → LChain)) : Smp ι := (q.1, fun i σ => match σ with
  | [] => some (0, (q.1.1 i, q.1.2))
  | [k] => q.2 i k
  | _ => none)

omit [Fintype ι] in
theorem meas_glue1 : Measurable (glue1 (ι := ι)) := by
  refine measurable_fst.prodMk (measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun σ => ?_)
  rcases σ with _ | ⟨k, _ | ⟨m, σ⟩⟩
  · exact measurable_some.comp (measurable_const.prodMk (((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp measurable_fst)))
  · exact (measurable_pi_apply (X := fun _ : ℕ => Option (ℝ × (ℝ × ℝ))) k).comp ((measurable_pi_apply (X := fun _ : ι => LChain) i).comp measurable_snd)
  · exact measurable_const

theorem glue1_eq (F : Family n1 Q B J a T N) : ∀ᵐ ω ∂J, glue1 (stt a T ω, fun i => (N i ω).row []) = lv 1 a T N ω := by
  filter_upwards [F.top] with ω hω
  refine Prod.ext rfl (funext fun i => funext fun σ => ?_)
  rcases σ with _ | ⟨k, _ | ⟨m, σ⟩⟩
  · show some _ = if ([] : List ℕ).length ≤ 1 then N i ω [] else none
    rw [ite_eq_left (by simp), hω i]; rfl
  · show N i ω [k] = if [k].length ≤ 1 then N i ω [k] else none
    rw [ite_eq_left (by simp)]
  · show none = if (k :: m :: σ).length ≤ 1 then N i ω (k :: m :: σ) else none
    rw [ite_eq_right (by simp)]

/-- The level `n+2` from the level `n+1` and its chains. -/
def glue2 {n : ℕ} (q : Smp ι × (Nod ι n → LChain)) : Smp ι := (q.1.1, fun i σ => match σ with
  | [] => q.1.2 i []
  | k :: τ => if h : τ.length = n + 1 then q.2 (i, ⟨τ, h⟩) k else q.1.2 i (k :: τ))

omit [Fintype ι] in
theorem meas_glue2 {n : ℕ} : Measurable (glue2 (ι := ι) (n := n)) := by
  refine (measurable_fst.comp measurable_fst).prodMk (measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun σ => ?_)
  rcases σ with _ | ⟨k, τ⟩
  · exact (meas_smp_node i []).comp measurable_fst
  · by_cases h : τ.length = n + 1
    · simp only [dite_eq_left h]
      exact (measurable_pi_apply (X := fun _ : ℕ => Option (ℝ × (ℝ × ℝ))) k).comp
        ((measurable_pi_apply (X := fun _ : Nod ι n => LChain) (i, ⟨τ, h⟩)).comp measurable_snd)
    · simp only [dite_eq_right h]
      exact (meas_smp_node i (k :: τ)).comp measurable_fst

omit [Fintype ι] [MeasurableSpace Ω] in
theorem glue2_eq {n : ℕ} (ω : Ω) : glue2 (n := n) (lv (n + 1) a T N ω, fun r => (N r.1 ω).row r.2.1) = lv (n + 2) a T N ω := by
  refine Prod.ext rfl (funext fun i => funext fun σ => ?_)
  rcases σ with _ | ⟨k, τ⟩
  · show (if ([] : List ℕ).length ≤ n + 1 then N i ω [] else none) = if ([] : List ℕ).length ≤ n + 2 then N i ω [] else none
    rw [ite_eq_left (by simp), ite_eq_left (by simp)]
  · show (if h : τ.length = n + 1 then N i ω (k :: τ) else if (k :: τ).length ≤ n + 1 then N i ω (k :: τ) else none) =
      if (k :: τ).length ≤ n + 2 then N i ω (k :: τ) else none
    simp only [List.length_cons]
    by_cases h : τ.length = n + 1
    · rw [dite_eq_left h, ite_eq_left (by omega)]
    · rw [dite_eq_right h]
      by_cases h2 : τ.length + 1 ≤ n + 1
      · rw [ite_eq_left h2, ite_eq_left (by omega)]
      · rw [ite_eq_right h2, ite_eq_right (by omega)]

end CriticalFK.P458
