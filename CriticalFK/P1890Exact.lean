import CriticalFK.P1890Core
import CriticalFK.P1836Mean
import CriticalFK.P1832Read
import CriticalFK.P1828
import CriticalFK.P1869Defs
import CriticalFK.P1841

/-! P1890, one stage. For a function g of bare map and loop with values in [0,1] the mean of g at the central loop is the mean of the chance-weighted sum
`spread` of g over all loops (`mean_exact`); and the readings of a bare map (area, loops, size, `mainBlue`) are Borel. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1890
open ST3 P1830 I01 P704 P1836

/-- Area, loops, size and blue area of the main loop. -/
abbrev Place := (ST1.AreaMeasure × LoopCollection) × (ℝ × ℝ)

instance loop_second : SecondCountableTopology Loop := ST3.loop_polish.toSecondCountableTopology
instance area_second : SecondCountableTopology ST1.AreaMeasure := inferInstance
instance area_borel : BorelSpace ST1.AreaMeasure := inferInstance
instance place_borel : BorelSpace (Place × Loop) := inferInstance

def readAt (P : ℝ) (b : Bare) : Place := ((areaAt b,loopsAt b),(pairAreaUnit P * (2 * (b.1 + 1) : ℝ),mainBlue b))

def placeOf (v : Label) : Place := ((v.1.1.1.2,v.1.1.2),(Real.exp (2 * v.1.2),v.2))

theorem placeOf_measurable : Measurable placeOf :=
  ((P1841.state_area_measurable).prodMk measurable_fst.fst.snd).prodMk
    ((Real.measurable_exp.comp (measurable_const.mul measurable_fst.snd)).prodMk measurable_snd)

theorem readAt_measurable (P : ℝ) : Measurable (readAt P) := by
  have h1 : Measurable areaAt := by
    have h : Measurable (P539.areaRead ∘ P1828.dress) := P539.areaRead_measurable.comp P1828.dress_measurable
    exact h
  have h2 : Measurable loopsAt := by
    have h : Measurable (P539.loopsRead ∘ P1828.dress) := P539.loopsRead_measurable.comp P1828.dress_measurable
    exact h
  have h3 : Measurable fun b : Bare => (pairAreaUnit P * (2 * (b.1 + 1) : ℝ)) :=
    P191.measurable_sigma_out _ fun k => (measurable_const : Measurable fun _ : ST1.Sample (ST4.size k) => pairAreaUnit P * (2 * (k + 1) : ℝ))
  exact (h1.prodMk h2).prodMk (h3.prodMk mainBlue_measurable)

/-- A function of bare map and loop which is Borel in the marks. -/
def LoopFun (g : ∀ b : Bare, Loops b → ℝ) : Prop :=
  ∀ (k : ℕ) (c : ST1.F (ST4.size k)) (i : ST1.Interface (ST1.representative c).1.val (ST1.representative c).2),
    Measurable fun p : ST1.MarkTriple (ST1.representative c).1.val => g ⟨k,⟨c,p⟩⟩ i

theorem link_fun {f : ST1.Sphere → ℝ} (hf : Continuous f) : LoopFun fun b i => linkMean b i f := fun k c i => by
  have h (t : ST1.Flag (ST4.size k)) : Measurable fun p : ST1.MarkTriple (ST1.representative c).1.val => f (startAt ⟨k,⟨c,p⟩⟩ t) :=
    (hf.comp (P266.point_continuous (ST1.representative c).1
      (ST1.flagInclusion (ST1.representative c).1.val t (ST1.triangleCorner 0)))).measurable
  let T : Finset (ST1.Flag (ST4.size k)) := Finset.univ.filter fun t =>
    (ST1.interfaceGraph (ST1.representative c).1.val (ST1.representative c).2).connectedComponentMk t = i ∧ t.2 = false
  change Measurable fun p : ST1.MarkTriple (ST1.representative c).1.val => (T.card : ℝ)⁻¹ * ∑ t ∈ T, f (startAt ⟨k,⟨c,p⟩⟩ t)
  exact measurable_const.mul (Finset.measurable_fun_sum _ fun t _ => h t)

theorem ring_fun {h : Loop → ℝ} (hh : Measurable h) : LoopFun fun b i => h (ringAt b i) := fun k c i =>
  hh.comp (P1836.ring_continuous k c i).measurable

theorem place_fun (P : ℝ) {G : Place × Loop → ℝ} (hG : Measurable G) : LoopFun fun b i => G (readAt P b,ringAt b i) := fun k c i => by
  have h1 : Measurable fun p : ST1.MarkTriple (ST1.representative c).1.val => (⟨k,⟨c,p⟩⟩ : Bare) :=
    (P191.measurable_sigma_in (E := fun k => ST1.Sample (ST4.size k)) k).comp (P1861.sigma_embedding c).measurable
  exact hG.comp (((readAt_measurable P).comp h1).prodMk (P1836.ring_continuous k c i).measurable)

section Mean
variable {g : ∀ b : Bare, Loops b → ℝ}

def flagFun (g : ∀ b : Bare, Loops b → ℝ) : FlagFun := fun b t => ENNReal.ofReal (g b (loopThrough b t))

theorem flagFun_borel (hg : LoopFun g) : Borel (flagFun g) := fun k t => by
  refine P191.measurable_sigma_out _ fun c => ?_
  exact (hg k c ((ST1.interfaceGraph (ST1.representative c).1.val (ST1.representative c).2).connectedComponentMk t)).ennreal_ofReal

theorem average_eq (P : ℝ) (b : Bare) (h0 : ∀ i, 0 ≤ g b i) : average P (flagFun g) b = ENNReal.ofReal (spread P b (g b)) := by
  have e1 : ∑ t, weightAt P b t * flagFun g b t = ∑ i : Loops b, (∑ t with loopThrough b t = i, weightAt P b t) * ENNReal.ofReal (g b i) := by
    rw [← Finset.sum_fiberwise (s := Finset.univ) (g := loopThrough b)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun t ht => by rw [flagFun, (Finset.mem_filter.1 ht).2]
  rw [P1836.average, e1, spread, ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (P1840.chance_nonneg _ _ _) (h0 i), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_mul (P1840.chance_nonneg _ _ _), ← mul_assoc]
  congr 1
  rcases eq_or_ne (massAt P b) 0 with h | h
  · have : ∑ t with loopThrough b t = i, weightAt P b t = 0 :=
      Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero_iff.1 h t (Finset.mem_univ _)
    rw [chanceAt, this]; simp
  · rw [chanceAt, ENNReal.ofReal_toReal (ENNReal.div_ne_top (ENNReal.sum_ne_top.2 fun t _ => weight_top P b t) h), mul_comm]
    rfl

theorem spread_measurable (hg : LoopFun g) (P : ℝ) (h0 : ∀ b i, 0 ≤ g b i) : Measurable fun b => spread P b (g b) := by
  have e : (fun b => spread P b (g b)) = fun b => (average P (flagFun g) b).toReal := funext fun b => by
    rw [average_eq P b (h0 b), ENNReal.toReal_ofReal]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (P1840.chance_nonneg _ _ _) (h0 b i)
  rw [e]; exact (average_measurable (flagFun_borel hg) P).ennreal_toReal

variable {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω}

theorem central_measurable (hx : IsSurface κ x) (hg : LoopFun g) (h0 : ∀ b i, 0 ≤ g b i) (j : ℕ) :
    Measurable fun ω => g (bare x j ω) (P1869.centralAt x j ω) := by
  have e : (fun ω => g (bare x j ω) (P1869.centralAt x j ω)) = fun ω => (onSample (flagFun g) (x.primary.finite j ω)).toReal :=
    funext fun ω => (ENNReal.toReal_ofReal (h0 _ _)).symm
  rw [e]
  exact ((onSample_measurable (flagFun_borel hg)).comp (finite_measurable hx j)).ennreal_toReal

/-- **Given the bare map the central loop is drawn with the chances.** -/
theorem mean_exact (hx : IsSurface κ x) (hg : LoopFun g) (h0 : ∀ b i, 0 ≤ g b i) (j : ℕ) :
    ∫ ω, spread (x.primary.scale j) (bare x j ω) (g (bare x j ω)) ∂x.primary.law =
      ∫ ω, g (bare x j ω) (P1869.centralAt x j ω) ∂x.primary.law := by
  have hs (ω) : 0 ≤ spread (x.primary.scale j) (bare x j ω) (g (bare x j ω)) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (P1840.chance_nonneg _ _ _) (h0 _ i)
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hs)
      ((spread_measurable hg _ h0).comp (bare_measurable hx j)).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun ω => h0 _ _) (central_measurable hx hg h0 j).aestronglyMeasurable]
  congr 1
  refine Eq.trans (lintegral_congr fun ω => ?_) (stage_mean (flagFun_borel hg) hx j).symm
  exact (average_eq _ _ (h0 _)).symm

end Mean

/-- The chances add up to at most one. -/
theorem spread_near (P : ℝ) (b : Bare) (u w : Loops b → ℝ) : |spread P b u - spread P b w| ≤ spread P b fun i => |u i - w i| := by
  unfold spread
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (P1840.chance_nonneg _ _ _)]

theorem spread_bounds {P : ℝ} {b : Bare} (h : massAt P b ≠ 0) {u : Loops b → ℝ} (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) :
    0 ≤ spread P b u ∧ spread P b u ≤ 1 := by
  refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (P1840.chance_nonneg _ _ _) (hu i).1, ?_⟩
  rw [← P1840.chance_sum h]
  exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (P1840.chance_nonneg _ _ _) (hu i).2

end CriticalFK.P1890
#print axioms CriticalFK.P1890.mean_exact
