import CriticalFK.P10Sampling
import CriticalFK.ST2Sobolev
import CriticalFK.P10Mobius
import CriticalFK.P10ChartTransport
import CriticalFK.P10WindowUniqueness
import CriticalFK.P10Inversion

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.ST2

def standardMarks : Fin 3 → Sphere := ![pt 0, pt 1, pole]
def marks : Set Sphere := Set.range standardMarks
def punctured : Set Sphere := marksᶜ
def DistinctMarks (p : Fin 3 → Sphere) : Prop := Function.Injective p

/-- Extended complex fractional-linear map, including its pole and infinity. -/
def fractional (a b c d : ℂ) (p : Sphere) : Sphere :=
  p.elim (if c = 0 then pole else pt (a / c))
    (fun z => if c * z + d = 0 then pole else pt ((a * z + b) / (c * z + d)))

def IsMobius (f : Sphere ≃ₜ Sphere) : Prop :=
  ∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧ ∀ p, f p = fractional a b c d p

/-- The inverse coordinate: new coordinate → old coordinate. -/
def normalizingMap (p : Fin 3 → Sphere) : Sphere ≃ₜ Sphere :=
  if h : ∃ f : Sphere ≃ₜ Sphere, IsMobius f ∧ ∀ i, f (standardMarks i) = p i
  then h.choose else Homeomorph.refl Sphere

/-- Distributional meaning of h_new = h_old ∘ f + q log |f'| on every overlap.
`PullAdd` includes the inverse area Jacobian on test functions. -/
def FieldTransform (q : ℝ) (f : Sphere ≃ₜ Sphere)
    (hnew hold : PlaneField) : Prop :=
  ∀ (U V : Window) (ψ : ℂ → ℂ), MoT.Conf ψ V U →
    (∀ z ∈ points V, f (pt z) = pt (ψ z)) →
    PullAdd ψ (fun z => q * Real.log ‖deriv ψ z‖)
      (restrictField U hold) (restrictField V hnew)

def recoordinate (q : ℝ) (H : HMinusOne) (f : Sphere ≃ₜ Sphere) : HMinusOne :=
  Classical.epsilon (fun K => FieldTransform q f (localField q K) (localField q H))

/-- Independent, ordered sampling. There is no weighting by a fourth area point. -/
def threeAreaMarks (μ : Measure Sphere) : Measure (Fin 3 → Sphere) :=
  (μ.prod (μ.prod μ)).map (fun p => ![p.1, p.2.1, p.2.2])

def reembeddedArea (f : Sphere ≃ₜ Sphere) (μ : SphereProbability) : SphereProbability :=
  probabilityVersion ((μ : Measure Sphere).map f.symm)

def resampledState (s : State) (p : Fin 3 → Sphere) : State :=
  (recoordinate 2 s.1 (normalizingMap p), reembeddedArea (normalizingMap p) s.2)

def stateAndMarks (P : Law) : Measure (State × (Fin 3 → Sphere)) :=
  (P : Measure State).bind fun s =>
    (threeAreaMarks (s.2 : Measure Sphere)).map (fun p => (s, p))

def resampledLaw (P : Law) : Measure State :=
  (stateAndMarks P).map (fun sp => resampledState sp.1 sp.2)

theorem normalizingMap_spec {p : Fin 3 → Sphere} (hp : DistinctMarks p) :
    IsMobius (normalizingMap p) ∧ ∀ i, normalizingMap p (standardMarks i) = p i := by
  have hex : ∃ f : Sphere ≃ₜ Sphere, IsMobius f ∧ ∀ i, f (standardMarks i) = p i := by
    obtain ⟨a, b, c, d, hd, h0, h1, h2⟩ := P10.triple_coefficients (p 0) (p 1) (p 2)
      (fun h => (by decide : (0 : Fin 3) ≠ 1) (hp h))
      (fun h => (by decide : (0 : Fin 3) ≠ 2) (hp h))
      (fun h => (by decide : (1 : Fin 3) ≠ 2) (hp h))
    obtain ⟨f, hf⟩ := P10.exists_frac a b c d hd
    refine ⟨f, ⟨a, b, c, d, hd, hf⟩, ?_⟩
    intro i
    rw [hf]
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  rw [normalizingMap, dite_eq_left hex]
  exact hex.choose_spec

theorem normalizingMap_unique {p : Fin 3 → Sphere} (hp : DistinctMarks p)
    (f : Sphere ≃ₜ Sphere) (hf : IsMobius f) (hm : ∀ i, f (standardMarks i) = p i) :
    f = normalizingMap p := by
  obtain ⟨hg, hgm⟩ := normalizingMap_spec hp
  obtain ⟨a, b, c, d, hd, he⟩ := hf
  obtain ⟨a', b', c', d', hd', he'⟩ := hg
  have hmarks : ∀ i, P10.frac a b c d (standardMarks i) =
      P10.frac a' b' c' d' (standardMarks i) := by
    intro i
    exact (he _).symm.trans ((hm i).trans ((hgm i).symm.trans (he' _)))
  have hfrac := P10.frac_ext hd hd' (hmarks 0) (hmarks 1) (hmarks 2)
  ext x
  exact (he x).trans ((congrFun hfrac x).trans (he' x).symm)

theorem recoordinate_spec (q : ℝ) (H : HMinusOne) (f : Sphere ≃ₜ Sphere)
    (hf : IsMobius f) :
    FieldTransform q f (localField q (recoordinate q H f)) (localField q H) := by
  refine Classical.epsilon_spec (p := fun K =>
    FieldTransform q f (localField q K) (localField q H)) ?_
  obtain ⟨a, b, c, d, hd, he⟩ := hf
  have hconf := P10.mobiusLocal_conf a b c d hd
  obtain ⟨P, hPs, hPi, hPj⟩ := P10.exists_push hconf.diff hconf.inj
  obtain ⟨K, hK⟩ := P10.mobius_scalar_extension H a b c d hd P hPs hPi hPj
  obtain ⟨R, hR⟩ := P10.regular_scalar (P10.mobiusCorrection q a b c d)
    (P10.mobiusCorrection_continuous q a b c d hd)
    (P10.mobiusCorrection_bounded q a b c d hd)
  refine ⟨K + R, ?_⟩
  intro U V ψ hψ hψf
  have ho (z : ℂ) (hz : z ∈ points V) :
      c * z + d ≠ 0 ∧ P10.mobiusLocal a b c d z = ψ z :=
    P10.frac_finite ((he (pt z)).symm.trans (hψf z hz))
  exact P10.chart_transport q H K R a b c d hd P hPs hPj hK hR hψ
    (fun z hz => (ho z hz).1) (fun z hz => (ho z hz).2.symm)

theorem recoordinate_unique (q : ℝ) (H : HMinusOne) (f : Sphere ≃ₜ Sphere)
    (hf : IsMobius f) (K : HMinusOne)
    (hK : FieldTransform q f (localField q K) (localField q H)) :
    K = recoordinate q H f := by
  have hL := recoordinate_spec q H f hf
  obtain ⟨a, b, c, d, hd, he⟩ := hf
  have hconf := P10.mobiusLocal_conf a b c d hd
  have hchart (z : ℂ) (hz : z ∈ points (P10.mobiusWindow c d)) :
      f (pt z) = pt (P10.mobiusLocal a b c d z) := by
    rw [he]
    change P10.frac a b c d (pt z) = _
    rw [P10.frac_pt, if_neg hz]
    rfl
  exact P10.scalar_eq_on_mobiusWindow q K (recoordinate q H f) a b c d hd
    (Lib.N4_1.pullAdd_unique (fun _ hz => hconf.deriv_ne hz)
      (hK ⊤ _ _ hconf hchart) (hL ⊤ _ _ hconf hchart))

/-- Inversion is a round isometry, so the background-subtracted field is scalar at infinity. -/
theorem infinity_chart (q : ℝ) (H : HMinusOne) :
    let f := normalizingMap ![pole, pt 1, pt 0]
    FieldTransform 0 f (scalarPlane (recoordinate q H f)) (scalarPlane H) := by
  have hd : (0 : ℂ) * 0 - 1 * 1 ≠ 0 := by norm_num
  obtain ⟨e, he⟩ := P10.exists_frac 0 1 1 0 hd
  have hm : IsMobius e := ⟨0, 1, 1, 0, hd, he⟩
  have hp : DistinctMarks ![pole, pt 1, pt 0] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [pt, pole]
  have hmarks : ∀ i, e (standardMarks i) = (![pole, pt 1, pt 0] : Fin 3 → Sphere) i := by
    intro i
    rw [he]
    fin_cases i <;> simp [standardMarks, P10.frac_pt, P10.frac_pole]
  have hnorm := normalizingMap_unique hp e hm hmarks
  change FieldTransform 0 _ (scalarPlane (recoordinate q H _)) (scalarPlane H)
  rw [← hnorm]
  have hc := P10.mobiusLocal_conf 0 1 1 0 hd
  obtain ⟨P, hPs, hPi, hPj⟩ := P10.exists_push hc.diff hc.inj
  obtain ⟨K, hK⟩ := P10.mobius_scalar_extension H 0 1 1 0 hd P hPs hPi hPj
  have ht (s : ℝ) : FieldTransform s e (localField s K) (localField s H) := by
    intro U V ψ hψ hψe
    have ho (z : ℂ) (hz : z ∈ points V) :=
      P10.frac_finite ((he (pt z)).symm.trans (hψe z hz))
    have hh := P10.chart_transport s H K 0 0 1 1 0 hd P hPs hPj hK
      (P10.inversion_regular s) hψ (fun z hz => (ho z hz).1)
      (fun z hz => (ho z hz).2.symm)
    simpa only [add_zero] using hh
  rw [← recoordinate_unique q H e hm K (ht q)]
  simpa only [P10.localField_zero] using ht 0

theorem threeAreaMarks_distinct (μ : SphereProbability)
    (hμ : ∀ x : Sphere, (μ : Measure Sphere) {x} = 0) :
    ∀ᵐ p ∂threeAreaMarks μ, DistinctMarks p := by
  letI : SecondCountableTopology Sphere := P10.sphere_secondCountable
  have hne (x : Sphere) : ∀ᵐ y ∂(μ : Measure Sphere), y ≠ x := by
    simpa only [ae_iff, not_not, setOf_eq_eq_singleton] using hμ x
  have hD : MeasurableSet {p : Fin 3 → Sphere | DistinctMarks p} := by
    simp only [DistinctMarks, Function.Injective, setOf_forall]
    apply MeasurableSet.iInter
    intro i
    apply MeasurableSet.iInter
    intro j
    by_cases hij : i = j
    · simp only [hij, implies_true, setOf_true, MeasurableSet.univ]
    · simp only [hij, imp_false]
      exact (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl
  have hm : Measurable (fun p : Sphere × (Sphere × Sphere) =>
      (![p.1, p.2.1, p.2.2] : Fin 3 → Sphere)) := by
    apply measurable_pi_lambda
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] <;> fun_prop
  have htr : ∀ᵐ p ∂(μ : Measure Sphere).prod ((μ : Measure Sphere).prod μ),
      p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 := by
    apply (Measure.ae_prod_iff_ae_ae
      ((measurableSet_eq_fun measurable_fst (measurable_fst.comp measurable_snd)).compl.inter
        ((measurableSet_eq_fun measurable_fst (measurable_snd.comp measurable_snd)).compl.inter
          (measurableSet_eq_fun (measurable_fst.comp measurable_snd)
            (measurable_snd.comp measurable_snd)).compl))).mpr
    apply ae_of_all
    intro x
    apply (Measure.ae_prod_iff_ae_ae
      ((measurableSet_eq_fun measurable_const measurable_fst).compl.inter
        ((measurableSet_eq_fun measurable_const measurable_snd).compl.inter
          (measurableSet_eq_fun measurable_fst measurable_snd).compl))).mpr
    filter_upwards [hne x] with y hy
    filter_upwards [hne x, hne y] with z hzx hzy
    exact ⟨hy.symm, hzx.symm, hzy.symm⟩
  apply (ae_map_iff hm.aemeasurable hD).mpr
  filter_upwards [htr] with p hp
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

end CriticalFK.ST2
