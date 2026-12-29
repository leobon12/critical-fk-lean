import CriticalFK.P579PlanDefs
import CriticalFK.P570Area
import CriticalFK.P519Versions
import CriticalFK.P372Prob
import CriticalFK.P502Reader
import CriticalFK.P368Flags
import CriticalFK.I01StatementsOrdinary

/-! P1493, small mesh: along an ordinary extraction all closed flags become small in the uniformized
chart, and smallness of the flags is a measurable (closed in the marks) condition. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1493
open I01 P579

/-- The uniformized position of a point of a flag. -/
def pos {k : ℕ} (x : FiniteSample k) (t : ST1.Flag (ST4.size k)) (p : ST1.Triangle) : ST1.Sphere :=
  ST4.uniformization (ST1.representative x.1.1).1 x.1.2
    (ST1.flagInclusion (ST1.representative x.1.1).1.val t p)

def FlagFine {k : ℕ} (x : FiniteSample k) (ε : ℝ) : Prop :=
  ∀ t p q, dist (pos x t p) (pos x t q) ≤ ε

theorem flagFine_measurable (ε : ℝ) : MeasurableSet {z : PalmSample | FlagFine z.2.1 ε} := by
  refine P519.palm_measurableSet (p := fun y => FlagFine y.2 ε) fun k => ?_
  have h : MeasurableSet {s : ST1.Sample (ST4.size k) |
      FlagFine ((s, fun _ => 0) : FiniteSample k) ε} := by
    apply P502.sigma_measurableSet
    intro c
    have hc : ∀ t p, Continuous fun m : ST1.MarkTriple (ST1.representative c).1.val =>
        pos (((⟨c, m⟩ : ST1.Sample (ST4.size k)), fun _ => 0) : FiniteSample k) t p := fun t p =>
      P266.point_continuous (ST1.representative c).1 (ST1.flagInclusion (ST1.representative c).1.val t p)
    have : IsClosed {m : ST1.MarkTriple (ST1.representative c).1.val |
        FlagFine (((⟨c, m⟩ : ST1.Sample (ST4.size k)), fun _ => 0) : FiniteSample k) ε} := by
      simp only [FlagFine, ofPred_forall]
      exact isClosed_iInter fun t => isClosed_iInter fun p => isClosed_iInter fun q =>
        isClosed_le ((hc t p).dist (hc t q)) continuous_const
    exact this.measurableSet
  exact h.preimage measurable_fst

/-- Small flags give small sides: a side lies in one flag, or in two flags with a common corner. -/
theorem mesh_of_fine {z : PalmSample} {ε : ℝ} (hε : 0 < ε) (h : FlagFine z.2.1 (ε / 3)) : Mesh z ε := by
  have h' : ∀ t p q, dist (zPlace z (ST1.flagInclusion (zMap z).1.val t p))
      (zPlace z (ST1.flagInclusion (zMap z).1.val t q)) ≤ ε / 3 := h
  refine ⟨fun t => ?_, fun a => ?_⟩
  · rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩ _ ⟨_, ⟨q, rfl⟩, rfl⟩
    exact (h' t p q).trans_lt (by linarith)
  · rcases a with t | q
    · rintro _ ⟨_, ⟨p, -, rfl⟩, rfl⟩ _ ⟨_, ⟨q, -, rfl⟩, rfl⟩
      exact (h' t p q).trans_lt (by linarith)
    · let t := S03.triangleFlag (zMap z) q
      let m := zPlace z (ST1.flagInclusion (zMap z).1.val t (ST1.triangleCorner 1))
      have hm : m = zPlace z (ST1.flagInclusion (zMap z).1.val (S03.seam (zMap z) t)
          (ST1.triangleCorner 1)) := by
        refine congrArg (zPlace z) (P368.side _ _ _ _ ?_).symm
        split_ifs <;> simp [ST1.barycentric, ST1.triangleCorner]
      have key : ∀ x ∈ zPlace z '' tutteSideTrace (zMap z) (.inr q), dist x m ≤ ε / 3 := by
        rintro _ ⟨_, ⟨p, -, rfl⟩ | ⟨p, -, rfl⟩, rfl⟩
        · exact h' _ _ _
        · rw [hm]; exact h' _ _ _
      intro x hx y hy
      have := dist_triangle_right x y m
      linarith [key x hx, key y hy]

variable {Ω : Type} [MeasurableSpace Ω]

theorem flagFine_eventually {x : OrdinaryData Ω} {i : ℤ} {ω : Ω} (h : x.NormalizedComparison i ω)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, FlagFine (x.finite i j ω).2.1 ε := by
  obtain ⟨H, f, h1, -, h3, h4⟩ := P570.comparison_maps h
  obtain ⟨δ, hδ, hm⟩ := P352.modulus h3 hε
  filter_upwards [hm, h1 δ hδ] with j hj hf t p q
  have hE : ∀ r, pos (x.finite i j ω).2.1 t r =
      f j (H j (ST1.flagInclusion (ST1.representative (x.finite i j ω).2.1.1.1).1.val t r)) :=
    fun r => (h4 j _).symm
  rw [hE, hE]
  exact (hj _ _ (hf t p q)).2.1.le

/-- A property which holds eventually along almost every ordinary extraction (in suitable units) has
probability tending to one: the bad sizes contain an extraction. -/
theorem tends_of_extraction {F : ℕ → Set PalmSample} (hF : ∀ j, MeasurableSet (F j)) {η : ℝ≥0}
    (hη : 0 < η) {j : ℕ → ℕ} (x : OrdinaryData Ω) (hx : IsOrdinaryExtraction x) {r : ℕ → ℕ}
    (hidx : x.index = j ∘ r) (h : ∀ᵐ ω ∂x.law, ∀ᶠ n in atTop, x.finite 0 n ω ∉ F (r n)) :
    ∃ n, ordinaryLaw ((2:ℝ)^(j (r n))) (F (r n)) < η := by
  obtain ⟨-, hprob, -, -, -, -, -, hfin, -⟩ := hx
  have hlaw : ∀ n, x.law {ω | x.finite 0 n ω ∈ F (r n)} = ordinaryLaw ((2:ℝ)^(j (r n))) (F (r n)) := by
    intro n
    have hp : x.perimeter 0 n = (2:ℝ)^(j (r n)) := by simp [OrdinaryData.perimeter, hidx]
    rw [← hp, ← (hfin 0 n).2, Measure.map_apply (hfin 0 n).1 (hF _)]
    rfl
  have hlim := P372.limsup_measure_le (μ := x.law)
    (F := fun n => {ω | x.finite 0 n ω ∈ F (r n)}) (fun n => (hfin 0 n).1 (hF _)) (A := univ)
    (h.mono fun ω hω _ => hω)
  rw [measure_univ, tsub_self] at hlim
  by_contra hcon
  push Not at hcon
  have h2 : (η : ℝ≥0∞) ≤ limsup (fun n => x.law {ω | x.finite 0 n ω ∈ F (r n)}) atTop :=
    le_limsup_of_frequently_le (Frequently.of_forall fun n => (hcon n).trans (hlaw n).symm.le)
  exact absurd (h2.trans hlim) (not_le.2 (by exact_mod_cast hη))

/-- The second clause of `P579.GapPorts`. -/
theorem mesh_tight (hex : OrdinaryExtractionExists) (ε : ℝ) (hε : 0 < ε) (η : ℝ≥0) (hη : 0 < η) :
    ∀ᶠ j : ℕ in atTop, ordinaryLaw ((2:ℝ)^j) {z | ¬ Mesh z ε} ≤ η := by
  by_contra hcon
  have hcon : ∃ᶠ j : ℕ in atTop, ¬ ordinaryLaw ((2:ℝ)^j) {z | ¬ Mesh z ε} ≤ η := by
    simpa only [Filter.Frequently, not_not] using hcon
  obtain ⟨j, hj, hbad⟩ := extraction_of_frequently_atTop hcon
  obtain ⟨Ω, _, x, r, hr, hidx, -, hx, -⟩ := hex j (fun _ => 1) hj fun _ => one_pos
  obtain ⟨n, hn⟩ := tends_of_extraction (F := fun _ => {z | ¬ FlagFine z.2.1 (ε / 3)})
    (fun _ => (flagFine_measurable _).compl) hη x hx hidx (by
      filter_upwards [hx.2.2.2.2.2.2.2.2.1] with ω hω
      filter_upwards [flagFine_eventually (hω 0).2.2 (by positivity : 0 < ε / 3)] with n hn
      exact not_not.2 hn)
  have hsub : {z : PalmSample | ¬ Mesh z ε} ⊆ {z | ¬ FlagFine z.2.1 (ε / 3)} :=
    fun z hz hf => hz (mesh_of_fine hε hf)
  exact hbad (r n) ((measure_mono hsub).trans hn.le)

end CriticalFK.P1493
