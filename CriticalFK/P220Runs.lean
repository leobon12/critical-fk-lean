import CriticalFK.P220Gasket
import IGBlueprint.Lib.N8_2ArcTwist

/-! From the finite wall arcs of the gasket graph to plane paths which run on finitely many
walls, near a given path. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open scoped Classical
namespace CriticalFK.P220
open S11 S10 P209 P202 IGBlueprint.Lib

/-- `f` runs from time `a` to time `b` on finitely many walls. -/
inductive Runs (S : WallSystem) (f : ℝ → Sph) : ℝ → ℝ → Prop
  | one {a b : ℝ} (i : ℕ) (hab : a ≤ b) (h : ∀ t ∈ Icc a b, f t ∈ wallTrace S i) : Runs S f a b
  | join {a b c : ℝ} (h : Runs S f a b) (h' : Runs S f b c) : Runs S f a c

variable {S : WallSystem} {f f' : ℝ → Sph} {a b c : ℝ}

theorem Runs.le (h : Runs S f a b) : a ≤ b := by
  induction h with
  | one _ h _ => exact h
  | join _ _ h h' => exact h.trans h'

theorem Runs.congr (h : Runs S f a b) (he : ∀ t ∈ Icc a b, f' t = f t) : Runs S f' a b := by
  induction h with
  | one i hab h => exact .one i hab fun t ht => by rw [he t ht]; exact h t ht
  | join h h' ih ih' =>
    exact (ih fun t ht => he t ⟨ht.1, ht.2.trans h'.le⟩).join
      (ih' fun t ht => he t ⟨h.le.trans ht.1, ht.2⟩)

/-- A monotone change of clock. -/
theorem Runs.clock (h : Runs S f a b) {φ χ : ℝ → ℝ} (hφ : MonotoneOn φ (Icc (χ a) (χ b)))
    (hχ : MonotoneOn χ (Icc a b)) (he : ∀ t ∈ Icc a b, φ (χ t) = t) :
    Runs S (f ∘ φ) (χ a) (χ b) := by
  induction h with
  | @one a b i hab h =>
    have ha := left_mem_Icc.2 hab
    have hb := right_mem_Icc.2 hab
    have hc := hχ ha hb hab
    refine .one i hc fun t ht => h _ ⟨?_, ?_⟩
    · rw [← he a ha]; exact hφ (left_mem_Icc.2 hc) ht ht.1
    · rw [← he b hb]; exact hφ ht (right_mem_Icc.2 hc) ht.2
  | @join a b c h h' ih ih' =>
    have ma : a ∈ Icc a c := ⟨le_rfl, h.le.trans h'.le⟩
    have mb : b ∈ Icc a c := ⟨h.le, h'.le⟩
    have mc : c ∈ Icc a c := ⟨h.le.trans h'.le, le_rfl⟩
    have h1 := hχ ma mb h.le
    have h2 := hχ mb mc h'.le
    refine (ih (hφ.mono (Icc_subset_Icc le_rfl h2)) (hχ.mono (Icc_subset_Icc le_rfl h'.le))
      fun t ht => he t ⟨ht.1, ht.2.trans h'.le⟩).join
      (ih' (hφ.mono (Icc_subset_Icc h1 le_rfl)) (hχ.mono (Icc_subset_Icc h.le le_rfl))
        fun t ht => he t ⟨h.le.trans ht.1, ht.2⟩)

/-- The clock of a raw curve, extended to the line. -/
def line (p : RawCurve) (t : ℝ) : Sph := p (projIcc 0 1 zero_le_one t)

theorem line_continuous (p : RawCurve) : Continuous (line p) :=
  p.continuous.comp continuous_projIcc

theorem line_zero (p : RawCurve) : line p 0 = p 0 := congrArg p N1_1J.proj_zero
theorem line_one (p : RawCurve) : line p 1 = p 1 := congrArg p N1_1J.proj_one

theorem runs_conc {p q : RawCurve} (h : p 1 = q 0) (hp : Runs S (line p) 0 1)
    (hq : Runs S (line q) 0 1) : Runs S (line (N1_1J.conc (p, q))) 0 1 := by
  have hval : ∀ t (ht : t ∈ Icc (0 : ℝ) 1), line (N1_1J.conc (p, q)) t =
      if t ≤ 1 / 2 then line p (2 * t) else line q (2 * t - 1) := fun t ht => by
    unfold line N1_1J.conc
    rw [dite_eq_left h, projIcc_of_mem _ ht]; rfl
  have h1 := hp.clock (φ := fun t => 2 * t) (χ := fun t => t / 2)
    (fun x _ y _ hxy => by dsimp; linarith) (fun x _ y _ hxy => by dsimp; linarith)
    fun t _ => by ring
  have h2 := hq.clock (φ := fun t => 2 * t - 1) (χ := fun t => (t + 1) / 2)
    (fun x _ y _ hxy => by dsimp; linarith) (fun x _ y _ hxy => by dsimp; linarith)
    fun t _ => by ring
  norm_num at h1 h2
  refine (h1.congr fun t ht => ?_).join (h2.congr fun t ht => ?_)
  · rw [hval t ⟨ht.1, by linarith [ht.2]⟩, ite_eq_left (by linarith [ht.2])]; rfl
  · rw [hval t ⟨by linarith [ht.1], ht.2⟩]
    split_ifs with h3
    · have : t = 1 / 2 := le_antisymm h3 (by linarith [ht.1])
      subst this
      simp only [Function.comp_apply]
      norm_num
      rw [line_one, line_zero, h]
    · rfl

/-- A finite wall-arc curve has a representative which runs on finitely many walls. -/
theorem arcs_runs {G : WallGraph} {j : ℕ} {b : Curve} (h : FiniteWallArcs G j b)
    (hv : ∀ L, G.vertex L → ∃ i, wallTrace S i = L.trace) :
    ∃ p : RawCurve, Curve.ofRaw p = b ∧ Runs S (line p) 0 1 := by
  induction h with
  | point z hz =>
    simp only [graphBall, mem_iUnion] at hz
    obtain ⟨L, ⟨hL, -⟩, hzL⟩ := hz
    obtain ⟨i, hi⟩ := hv L hL
    refine ⟨ContinuousMap.const _ z, ?_, .one i zero_le_one fun t _ => hi ▸ hzL⟩
    have h1 := Classical.epsilon_spec (p := fun p : RawCurve => ∀ u, p u = z)
      ⟨ContinuousMap.const _ z, fun _ => rfl⟩
    exact congrArg Curve.ofRaw (ContinuousMap.ext fun u => (h1 u).symm)
  | arc a L hL hd hs ha =>
    obtain ⟨i, hi⟩ := hv L hL
    refine ⟨a.rep, CurveMeas.ofRaw_rep a, .one i zero_le_one fun t ht => ?_⟩
    rw [hi]
    refine ha ⟨t, ht, ?_⟩
    unfold line
    rw [projIcc_of_mem _ ht]; exact CurveMeas.run_rep a ht
  | @join a b ha hb he iha ihb =>
    obtain ⟨p, rfl, hp⟩ := iha
    obtain ⟨q, rfl, hq⟩ := ihb
    rw [N4_3Rep.finish_ofRaw, N4_3Rep.start_ofRaw] at he
    exact ⟨_, (N8_2Arc.join_ofRaw p q he).symm, runs_conc he hp hq⟩

/-- Near points of a compact plane set are near in the plane. -/
theorem plane_near {K : Set ℂ} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ K, ∀ y ∈ K, sdist (pt x) (pt y) < δ → dist x y < ε := by
  let := CurveBorel.sphMetric
  by_contra hcon
  push Not at hcon
  choose! x hx y hy hd hfar using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨a, ha, φ, hφ, hxa⟩ := hK.tendsto_subseq hx
  obtain ⟨b, hb, ψ, hψ, hyb⟩ := hK.tendsto_subseq fun n => hy (φ n)
  have hxa' := hxa.comp hψ.tendsto_atTop
  have h1 : Tendsto (fun n => dist (pt (x (φ (ψ n)))) (pt (y (φ (ψ n))))) atTop
      (𝓝 (dist (pt a) (pt b))) :=
    ((pt_cont.tendsto a).comp hxa').dist ((pt_cont.tendsto b).comp hyb)
  have h2 : Tendsto (fun n => dist (pt (x (φ (ψ n)))) (pt (y (φ (ψ n))))) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => dist_nonneg)
      (fun n => (CurveBorel.dist_le_sdist _ _).trans (hd _).le) ?_
    exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (hφ.tendsto_atTop.comp hψ.tendsto_atTop)
  have hab : a = b := pt_inj (dist_eq_zero.1 (tendsto_nhds_unique h1 h2))
  have h3 := ge_of_tendsto' (hxa'.dist hyb) fun n => hfar (φ (ψ n))
  rw [hab, dist_self] at h3
  linarith

end CriticalFK.P220
