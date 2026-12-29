import CriticalFK.P61Markov
import CriticalFK.P61BoundaryBasic

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P61.Boundary
open S32 MoT MoT.Anc MoT.S03S2

lemma edgeInterval_eq_ball (z r : ℝ) : edgeInterval z r = Metric.ball z r :=
  (Real.ball_eq_Ioo z r).symm

lemma complex_closedBall_subset {c s z r : ℝ} (hs : 0 < s)
    (h : Metric.closedBall c s ⊆ edgeInterval z r) :
    Metric.closedBall (c : ℂ) s ⊆ Metric.ball (z : ℂ) r := by
  have hl : c - s ∈ Metric.closedBall c s := by
    rw [Real.closedBall_eq_Icc]; exact ⟨le_rfl, by linarith⟩
  have hu : c + s ∈ Metric.closedBall c s := by
    rw [Real.closedBall_eq_Icc]; exact ⟨by linarith, le_rfl⟩
  have he : s + |c-z| < r := by
    have h₁ := (h hl).1
    have h₂ := (h hu).2
    rcases le_total 0 (c-z) with hp | hn
    · rw [abs_of_nonneg hp]; linarith
    · rw [abs_of_nonpos hn]; linarith
  intro w hw
  apply Metric.mem_ball.mpr
  calc
    dist w (z : ℂ) ≤ dist w (c : ℂ) + dist (c : ℂ) (z : ℂ) := dist_triangle _ _ _
    _ ≤ s + |c-z| := add_le_add (Metric.mem_closedBall.mp hw) (by rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs])
    _ < r := he

lemma realPart_mem {w : ℂ} {c s : ℝ} (h : w ∈ Metric.ball (c : ℂ) s) :
    w.re ∈ edgeInterval c s := by
  rw [edgeInterval_eq_ball, Metric.mem_ball, Real.dist_eq]
  have ha := Complex.abs_re_le_norm (w - (c : ℂ))
  simp only [Complex.sub_re, Complex.ofReal_re] at ha
  exact ha.trans_lt (by simpa [dist_eq_norm] using Metric.mem_ball.mp h)

lemma complex_balls_disjoint {c d s t : ℝ}
    (h : Disjoint (edgeInterval c s) (edgeInterval d t)) :
    Disjoint (Metric.ball (c : ℂ) s) (Metric.ball (d : ℂ) t) := by
  apply disjoint_left.mpr
  intro w hw hv
  exact disjoint_left.mp h (realPart_mem hw) (realPart_mem hv)

lemma independent_edge_parts {z r : ℝ} {m : ℕ} (c s : Fin m → ℝ)
    (hs : ∀ i, 0 < s i ∧ Metric.closedBall (c i) (s i) ⊆ edgeInterval z r)
    (hd : Pairwise fun i j => Disjoint (edgeInterval (c i) (s i)) (edgeInterval (c j) (s j))) :
    ∃ (g : ∀ i, Fld (S01.diskWindow z r) → Fld (S01.diskWindow (c i) (s i)))
      (w : Fin m → Fld (S01.diskWindow z r) → ℂ → ℝ),
      (∀ i, Measurable (g i) ∧ (S01.diskLaw z r).map (g i) = S01.diskLaw (c i) (s i)) ∧
      iIndepFun g (S01.diskLaw z r) ∧
      (∀ i h, ContinuousOn (w i h) (points (halfBallW (c i) (s i)) ∪ onLine (edgeInterval (c i) (s i)))) ∧
      ∀ᵐ h ∂S01.diskLaw z r, ∀ i,
        restrictField (halfBallW (c i) (s i)) (S03F1.evenFld (halfBallW z r) h) =
          S03F1.evenFld (halfBallW (c i) (s i)) (g i h) + regular (halfBallW (c i) (s i)) (w i h) := by
  obtain ⟨g, w, hgl, hind, hw, he⟩ := P61.independent_disk_parts
    (fun i => (c i : ℂ)) s (fun i => ⟨(hs i).1, complex_closedBall_subset (hs i).1 (hs i).2⟩)
    (fun i j hij => complex_balls_disjoint (hd hij))
  refine ⟨g, fun i h => evenFn (w i h), hgl, hind, fun i h =>
    (evenFn_cont ball_star (hw i h)).mono (S03A9A.line_sub _ _), ?_⟩
  filter_upwards [he] with h hh i
  have hle : ballW (c i) (s i) ≤ ballW z r :=
    Metric.ball_subset_closedBall.trans (complex_closedBall_subset (hs i).1 (hs i).2)
  calc
    _ = S03F1.evenFld (halfBallW (c i) (s i)) (restrictField (ballW (c i) (s i)) h) :=
      S03A9A.even_rest hle h
    _ = S03F1.evenFld (halfBallW (c i) (s i))
        (g i h + regular (S01.diskWindow (c i) (s i)) (w i h)) := congrArg _ (hh i)
    _ = _ := by
      rw [even_add (U := S01.diskWindow (c i) (s i))
        (V := halfBallW (c i) (s i)) ball_star (half_le _ _)]
      rw [even_reg (U := S01.diskWindow (c i) (s i))
        (V := halfBallW (c i) (s i)) ball_star (half_le _ _) (hw i h)]

end CriticalFK.P61.Boundary
