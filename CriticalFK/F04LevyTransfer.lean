import CriticalFK.F04PathDefinitions

/-! # Measurable transport of the raw Lévy processes. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.F04.Transfer

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {Q : Measure Ω'}

lemma independent_map_iff [IsProbabilityMeasure P] {ι : Type*} [Fintype ι]
    {φ : Ω → Ω'} (hφ : Measurable φ) {X : ι → Ω' → ℝ} (hm : ∀ i, Measurable (X i)) :
    iIndepFun X (P.map φ) ↔ iIndepFun (fun i ω => X i (φ ω)) P := by
  letI : IsProbabilityMeasure (P.map φ) :=
    (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).mpr inferInstance
  have hm' : ∀ i, Measurable (fun ω => X i (φ ω)) := fun i => (hm i).comp hφ
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (hm i).aemeasurable),
    iIndepFun_iff_map_fun_eq_pi_map (fun i => (hm' i).aemeasurable),
    Measure.map_map (Measurable.of_eval hm) hφ]
  simp_rw [Measure.map_map (hm _) hφ]
  rfl

lemma independent_pair_map_iff [IsProbabilityMeasure P]
    {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {φ : Ω → Ω'} (hφ : Measurable φ) {X : Ω' → E} {Y : Ω' → F}
    (hX : Measurable X) (hY : Measurable Y) :
    IndepFun X Y (P.map φ) ↔ IndepFun (fun ω => X (φ ω)) (fun ω => Y (φ ω)) P := by
  have hX' : Measurable (fun ω => X (φ ω)) := hX.comp hφ
  have hY' : Measurable (fun ω => Y (φ ω)) := hY.comp hφ
  rw [indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable,
    indepFun_iff_map_prod_eq_prod_map_map hX'.aemeasurable hY'.aemeasurable,
    Measure.map_map (hX.prodMk hY) hφ, Measure.map_map hX hφ, Measure.map_map hY hφ]
  rfl

lemma levy_scale {X : ℝ≥0 → Ω → ℝ} (hX : MoT.Lev.IsLevy X P) (r : ℝ) :
    MoT.Lev.IsLevy (fun t ω => r * X t ω) P where
  meas t := (hX.meas t).const_mul r
  zero := hX.zero.mono fun ω hω => by simp only [hω, mul_zero]
  indep := by
    intro n t ht
    simpa only [Function.comp_def, mul_sub] using
      (hX.indep n t ht).comp (fun _ x => r * x) (fun _ => by fun_prop)
  stat s t hst := by
    simpa only [Function.comp_def, mul_sub] using
      (hX.stat s t hst).comp (show Measurable (fun x : ℝ => r * x) by fun_prop)
  cadlag := hX.cadlag.mono fun ω hω =>
    hω.continuous_comp (show Continuous (fun x : ℝ => r * x) by fun_prop)

lemma levy_pullback [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : ℝ≥0 → Ω' → ℝ} (hX : MoT.Lev.IsLevy X Q) (hm : ∀ t, Measurable (X t))
    {φ : Ω → Ω'} (hφ : MeasurePreserving φ P Q) :
    MoT.Lev.IsLevy (fun t ω => X t (φ ω)) P where
  meas t := ((hm t).comp hφ.measurable).aemeasurable
  zero := hφ.quasiMeasurePreserving.ae hX.zero
  indep := by
    intro n t ht
    have hmi : ∀ i : Fin n, Measurable (fun ω => X (t i.succ) ω - X (t i.castSucc) ω) :=
      fun i => (hm _).sub (hm _)
    apply (independent_map_iff hφ.measurable
      hmi).mp
    rw [hφ.map_eq]
    exact hX.indep n t ht
  stat s t hst := by
    refine ⟨((hm t).sub (hm s) |>.comp hφ.measurable).aemeasurable,
      ((hm (t - s)).comp hφ.measurable).aemeasurable, ?_⟩
    have h := (hX.stat s t hst).map_eq
    have hms : Measurable (fun ω => X t ω - X s ω) := (hm t).sub (hm s)
    rw [← hφ.map_eq, Measure.map_map hms hφ.measurable,
      Measure.map_map (hm (t - s)) hφ.measurable] at h
    exact h
  cadlag := hφ.quasiMeasurePreserving.ae hX.cadlag

lemma levy_congr {X Y : ℝ≥0 → Ω → ℝ} (hX : MoT.Lev.IsLevy X P)
    (he : ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω) : MoT.Lev.IsLevy Y P where
  meas t := (hX.meas t).congr (he.mono fun ω hω => hω t)
  zero := by filter_upwards [hX.zero, he] with ω hω he; rwa [← he 0]
  indep := by
    intro n t ht
    apply (hX.indep n t ht).congr
    intro i
    filter_upwards [he] with ω hω
    rw [hω, hω]
  stat s t hst := by
    have hi := hX.stat s t hst
    have hd : (fun ω => X t ω - X s ω) =ᵐ[P] (fun ω => Y t ω - Y s ω) := by
      filter_upwards [he] with ω hω
      rw [hω, hω]
    exact (IdentDistrib.of_ae_eq hi.aemeasurable_fst hd).symm.trans
      (hi.trans (IdentDistrib.of_ae_eq hi.aemeasurable_snd (he.mono fun ω hω => hω _)))
  cadlag := by
    filter_upwards [hX.cadlag, he] with ω hω he
    have : MoT.Lev.path X ω = MoT.Lev.path Y ω := funext he
    rwa [← this]

/-- Transport to a sample space on which every path is already càdlàg.
This avoids asserting measurability of the càdlàg subset of the full product space. -/
lemma levy_map [IsProbabilityMeasure P] {X : ℝ≥0 → Ω' → ℝ}
    (hm : ∀ t, Measurable (X t)) (hc : ∀ ω, IsCadlag (fun t => X t ω))
    {φ : Ω → Ω'} (hφ : Measurable φ)
    (hX : MoT.Lev.IsLevy (fun t ω => X t (φ ω)) P) :
    MoT.Lev.IsLevy X (P.map φ) where
  meas t := (hm t).aemeasurable
  zero := (ae_map_iff hφ.aemeasurable (measurableSet_eq_fun (hm 0) measurable_const)).mpr hX.zero
  indep := by
    intro n t ht
    have hmi : ∀ i : Fin n, Measurable (fun ω => X (t i.succ) ω - X (t i.castSucc) ω) :=
      fun i => (hm _).sub (hm _)
    exact (independent_map_iff hφ hmi).mpr (hX.indep n t ht)
  stat s t hst := by
    refine ⟨((hm t).sub (hm s)).aemeasurable, (hm (t - s)).aemeasurable, ?_⟩
    have hms : Measurable (fun ω => X t ω - X s ω) := (hm t).sub (hm s)
    rw [Measure.map_map hms hφ, Measure.map_map (hm (t - s)) hφ]
    exact (hX.stat s t hst).map_eq
  cadlag := .of_forall hc

#print axioms levy_map
#print axioms levy_pullback

end CriticalFK.F04.Transfer
