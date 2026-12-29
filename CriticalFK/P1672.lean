import CriticalFK.P1672Loops
import CriticalFK.P1672Match
import CriticalFK.P189Length
import CriticalFK.P192Length
import CriticalFK.P192Limit
import CriticalFK.P565Fields

/-! P1672: the matching of all loops in the copy, `P1641.Gap6`. One parametrization is fixed for every loop of every class;
the intrinsic length is replaced by a Borel version, which is right for almost every sphere. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1672
open I01 P557 P1641 ST3

local instance : PolishSpace Loop := loop_polish

theorem mat_congr {I : Type} {ε : ℝ} {a a' : I → Loop} {p q : I → ℝ} {Γ : LoopCollection} {l l' : Loop → ℝ}
    (ha : ∀ i, a i = a' i) (hl : ∀ j : Occurrence Γ, l (occurrenceLoop j) = l' (occurrenceLoop j))
    (h : Mat ε a p q Γ l) : Mat ε a' p q Γ l' := by
  obtain rfl : a = a' := funext ha
  obtain ⟨A,B,g,g1,g2,g3⟩ := h
  exact ⟨A,B,g,fun i => by rw [← hl]; exact g1 i,g2,g3⟩

/-- Perimeters in the unit of the map. -/
def bl (c : Cls) (i : Src c) : ℝ := (S03.bluePerimeter c.map i : ℝ) / S03.B (ST4.size c.1)
def rd (c : Cls) (i : Src c) : ℝ := (S03.redPerimeter c.map i : ℝ) / S03.B (ST4.size c.1)

/-- The sampled sphere of a record. -/
def sph (e : Rec) : S09.SphereSample := e.2.1.2.1.1.1

theorem sph_measurable : Measurable sph := measurable_snd.fst.snd.fst.fst.fst

/-- The matching at the stage n with tolerance ε, with the fixed loops and a function ℓ for the length. -/
def At (L : ST2.State × Loop → ℝ) (ε : ℝ) (n : ℕ) (e : Rec) : Prop :=
  Mat ε (fun i => lp (cls (e.1 n).1) i (e.1 n)) (bl (cls (e.1 n).1)) (rd (cls (e.1 n).1)) (sph e).1.2
    fun x => L ((sph e).1.1,x)

/-- The Borel form of the comparison. -/
def Good (L : ST2.State × Loop → ℝ) (e : Rec) : Prop :=
  (∀ n, ∀ i, Par (cls (e.1 n).1) i) ∧ ∀ m : ℕ, ∃ N, ∀ n, N ≤ n → At L (1 / ((m : ℝ) + 1)) n e

theorem cls_measurable (n : ℕ) (c : Cls) : MeasurableSet {e : Rec | cls (e.1 n).1 = c} :=
  (stage_measurable n).fst (measurableSet_setOfPred.2 (P1157.two_callers [] [] fun k M _ _ => ((⟨k,M⟩ : Cls) = c)))

theorem at_umeasurable {L : ST2.State × Loop → ℝ} (hL : Measurable L) {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    LQGMetric.UMeasurableSet {e | At L ε n e} := by
  have e : {e | At L ε n e} = ⋃ c : Cls, {e : Rec | cls (e.1 n).1 = c} ∩
      {e | Mat ε (fun i => lp c i (e.1 n)) (bl c) (rd c) (sph e).1.2 fun x => L ((sph e).1.1,x)} := by
    ext e
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h => ⟨_,rfl,h⟩,fun ⟨c,h1,h2⟩ => by subst h1; exact h2⟩
  rw [e]
  refine .iUnion fun c => .inter (.of_measurableSet (cls_measurable n c)) (mat_umeasurable hε
    (fun i => (lp_measurable c i).comp (stage_measurable n)) _ _ sph_measurable.fst.snd ?_)
  exact hL.comp ((sph_measurable.comp measurable_fst).fst.fst.prodMk measurable_snd)

theorem good_umeasurable {L : ST2.State × Loop → ℝ} (hL : Measurable L) : LQGMetric.UMeasurableSet {e | Good L e} := by
  have e : {e | Good L e} = (⋂ n, ⋃ c : {c : Cls // ∀ i, Par c i}, {e : Rec | cls (e.1 n).1 = c.1}) ∩
      ⋂ m : ℕ, ⋃ N : ℕ, ⋂ n : ℕ, ⋂ _ : N ≤ n, {e | At L (1 / ((m : ℝ) + 1)) n e} := by
    ext e
    simp only [Good, mem_iUnion, mem_iInter, mem_inter_iff, mem_ofPred_eq]
    refine and_congr_left' (forall_congr' fun n => ⟨fun h => ⟨⟨_,h⟩,rfl⟩,fun ⟨c,h⟩ => ?_⟩)
    rw [h]; exact c.2
  rw [e]
  exact .inter (.iInter fun n => .iUnion fun c => .of_measurableSet (cls_measurable n c.1))
    (.iInter fun m => .iUnion fun N => .iInter fun n => .iInter fun _ => at_umeasurable hL (by positivity) n)

/-- The comparison of the copy at a record. -/
def Cmp (e : Rec) : Prop :=
  S09.FullLoopComparison (fun j => (⟨ST4.size (e.1 j).1.1,(e.1 j).1.2.1.1⟩ : S09.FiniteSample)) (sph e) fun j => place (e.1 j)

/-- Where the length is read correctly, the comparison is its Borel form. -/
theorem cmp_iff {L : ST2.State × Loop → ℝ} {e : Rec}
    (h : ∀ i : Occurrence (sph e).1.2, S09.intrinsicLength (sph e).1.1 (occurrenceLoop i) = L ((sph e).1.1,occurrenceLoop i)) :
    Cmp e ↔ Good L e := by
  constructor
  · rintro ⟨η,h1,h2⟩
    have h3 (n : ℕ) (i : Src (cls (e.1 n).1)) := lp_eq (e.1 n) i (h1 n i).1 (h1 n i).2
    refine ⟨fun n i => (h3 n i).1,fun m => ?_⟩
    obtain ⟨N,hN⟩ := eventually_atTop.1 (h2 (1 / ((m : ℝ) + 1)) (by positivity))
    exact ⟨N,fun n hn => mat_congr (a := fun i => loopOf (η n i)) (l := S09.intrinsicLength (sph e).1.1)
      (fun i => (h3 n i).2) h (hN n hn)⟩
  · rintro ⟨h1,h2⟩
    let η (n : ℕ) (i : Src (cls (e.1 n).1)) : ParametrizedLoop := after _ (e.1 n) (h1 n i).choose
    have h0 (n i) : Function.Injective (η n i) ∧ range (η n i) = pl (e.1 n) '' tr (cls (e.1 n).1) i :=
      ⟨after_simple _ (h1 n i).choose_spec.1,by rw [after_range, (h1 n i).choose_spec.2]⟩
    have h3 (n i) := (lp_eq (e.1 n) i (h0 n i).1 (h0 n i).2).2
    refine ⟨η,h0,fun ε hε => ?_⟩
    obtain ⟨m,hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨N,hN⟩ := h2 m
    refine eventually_atTop.2 ⟨N,fun n hn => ?_⟩
    exact mat_congr (a' := fun i => loopOf (η n i)) (l' := S09.intrinsicLength (sph e).1.1) (fun i => (h3 n i).symm)
      (fun j => (h j).symm) (Mat.mono hm.le (hN n hn))

section
variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}

theorem cmp_record {ω : Ω} (h : x.SpatialComparison ω) : Cmp (record x ω) := by
  have h4 := h.2.2.2.1
  have e : (fun j => place ((record x ω).1 j)) = x.primary.placement ω := funext fun j => place_stageOf x j ω
  unfold Cmp
  rw [e]
  exact h4

/-- What holds for almost every sampled sphere holds for the sphere of almost every sample. -/
theorem sphere_ae (hx : IsRawChartExtraction x) {P : S09.SphereSample → Prop} (h : ∀ᵐ y ∂S09.sphereSamplingLaw, P y) :
    ∀ᵐ ω ∂x.primary.law, P (x.sphere ω).1 := by
  have h1 : ∀ᵐ z ∂pairContinuumClass, P z.1.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae (P192.marked_of_sample h))
  exact ae_of_ae_map (hx.1.2.1.prodMk hx.1.2.2.1).aemeasurable (hx.1.2.2.2.1.ae_le h1)

/-- **The matching of all loops in the copy.** -/
theorem Gap6_of (h9 : CriticalFK.S08.P5_9) : CriticalFK.P1641.Gap6 := by
  intro Ω _ x hx
  obtain ⟨⟨L,hL,h1,-⟩,-⟩ := P189.IntrinsicLengthCorrect_of h9 P192.intrinsic_version_closed
  obtain ⟨N,hN,hNm,hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h1)
  have hg (e : Rec) (he : sph e ∉ N) : Cmp e ↔ Good L e := cmp_iff (by by_contra hc; exact he (hN hc))
  have h2 : ∀ᵐ ω ∂x.primary.law, sph (record x ω) ∉ N := sphere_ae hx (measure_eq_zero_iff_ae_notMem.1 hN0)
  have h3 : ∀ᵐ e ∂lawOf x, sph e ∉ N := ae_rebuilt hx (.of_measurableSet (sph_measurable hNm).compl) h2
  have h4 : ∀ᵐ e ∂lawOf x, Good L e := by
    refine ae_rebuilt hx (good_umeasurable hL) ?_
    filter_upwards [h2, hx.1.2.2.2.2.2] with ω a b using (hg _ a).1 (cmp_record b)
  filter_upwards [h3, h4] with e a b using (hg e a).2 b
end
end CriticalFK.P1672
