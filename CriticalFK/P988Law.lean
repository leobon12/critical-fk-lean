import CriticalFK.P609Plan
import CriticalFK.P211Shift

/-! P988: field marginals and transport to the surface sample space. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P988
open P609 P25 P25.Tr

theorem marginal {k : Kn} (hk : k.Vk) {N : Kernel Om HField}
    (hN : Ker k one N) {c : ℝ} (hc : k.val = (c, c)) :
    ((TK k one).P ⊗ₘ N).map Prod.snd = gffLaw hWin (fun _ => c) := by
  haveI := hN.mar
  haveI := (ok1 hk).prob
  haveI := P202.isProbability_gff Lib.N7_1F.hWin_adm c
  refine field_ext fun Φ => ?_
  have hi : Integrable (fun q : Om × HField => Complex.exp (Complex.I * (q.2 Φ : ℂ)))
      ((TK k one).P ⊗ₘ N) :=
    Integrable.of_bound ((P460.meas_exp Φ).comp measurable_snd).aestronglyMeasurable 1
      (ae_of_all _ fun q => P460.norm_exp1 _)
  rw [integral_map measurable_snd.aemeasurable (P460.meas_exp Φ).aestronglyMeasurable,
    Measure.integral_compProd hi]
  simp only [hN.ch]
  rw [mean_k hk one_pos', hc]
  have he : (fun u : HField => Complex.exp (Complex.I * (u Φ : ℂ))) = fun u => cis (u Φ) := by
    funext u; unfold cis; rw [mul_comm]
  rw [he, P202.gff_char_const Lib.N7_1F.hWin_adm c Φ]
  have hm : ∫ z in H, c * Φ z = c * ∫ z, Φ z := by
    rw [integral_const_mul]
    congr 1
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz =>
      notMem_tsupport_iff_eventuallyEq.mp (fun ht => hz (Φ.tsupport_subset ht)) |>.eq_of_nhds
  unfold gc charGaussian
  simp only [two_same]
  rw [hm]
  congr 1
  change Complex.I * _ - ((1 / 2 * QuantumZipper.zeroGFFTestCov H Φ Φ : ℝ) : ℂ) =
    Complex.I * _ - ((QuantumZipper.zeroGFFTestCov H Φ Φ : ℝ) : ℂ) / 2
  push_cast
  ring

theorem centered_marginal {k : Kn} (hk : k.Vk) {N : Kernel Om HField}
    (hN : Ker k one N) {c : ℝ} (hc : k.val = (c, c)) :
    ((TK k one).P ⊗ₘ N).map (fun q => shift q.2 (-c)) = P460.zeroLaw := by
  change ((TK k one).P ⊗ₘ N).map ((fun u : HField => shift u (-c)) ∘ Prod.snd) = _
  rw [← Measure.map_map (P211.meas_shift (-c)) measurable_snd, marginal hk hN hc,
    P211.gff_up Lib.N7_1F.hWin_adm, add_neg_cancel]

theorem ae_map_sfinite {Ω E : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace E] [StandardBorelSpace E] {μ : Measure Ω} [SFinite μ]
    {f : Ω → E} (hf : Measurable f) {p : E → Prop}
    (h : ∀ᵐ x ∂μ, p (f x)) : ∀ᵐ y ∂μ.map f, p y := by
  have hh (n : ℕ) : ∀ᵐ y ∂(sfiniteSeq μ n).map f, p y :=
    P25.ae_map_of_ae hf ((Measure.absolutelyContinuous_of_le (sfiniteSeq_le μ n)).ae_le h)
  rw [← sum_sfiniteSeq μ, Measure.map_sum hf.aemeasurable]
  exact Measure.ae_sum_iff.2 hh

theorem duo_map {N : Kernel Om HField} (hN : Ker .root one N) :
    (S41.D2.prod (Tr0.P ⊗ₘ N)).map (fun z => (z.1, z.2.2)) = S44.duoLaw := by
  haveI := hN.mar
  haveI := (ok1 (show Kn.Vk .root from trivial)).prob
  rw [show (fun z : HField × (Om × HField) => (z.1, z.2.2)) =
      Prod.map id Prod.snd from rfl, ← Measure.map_prod_map _ _ measurable_id measurable_snd,
    Measure.map_id, marginal (show Kn.Vk .root from trivial) hN rfl]
  rfl

theorem to_duo {N : Kernel Om HField} (hN : Ker .root one N) {p : S44.Duo → Prop}
    (h : ∀ᵐ z ∂S41.D2.prod (Tr0.P ⊗ₘ N), p (z.1, z.2.2)) : ∀ᵐ x ∂S44.duoLaw, p x := by
  haveI := hN.mar
  haveI := (ok1 (show Kn.Vk .root from trivial)).prob
  haveI := LQGMetric.standardBorelSpace_distOn hWin
  rw [← duo_map hN]
  exact ae_map_sfinite (measurable_fst.prodMk measurable_snd.snd) h

end CriticalFK.P988

#print axioms CriticalFK.P988.marginal
#print axioms CriticalFK.P988.centered_marginal
#print axioms CriticalFK.P988.ae_map_sfinite
#print axioms CriticalFK.P988.duo_map
#print axioms CriticalFK.P988.to_duo
#print axioms CriticalFK.P609.fresh
