import CriticalFK.P157Move
import CriticalFK.P131Whole
import CriticalFK.P129Path
import CriticalFK.P129Below

/-! P157: a constant added to the field changes the bound of all images by a factor. Deterministic. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal
namespace CriticalFK.P157
open S04 S06

/-- A constant added to the field. -/
lemma image_const {h g : StripField} {k : ℝ≥0∞} (hk0 : k ≠ 0) (hk : k ≠ ⊤)
    (hl : ∀ p : InteriorPath (points dWin), length (unitProxy 2 g) p.1 0 1 ≤ k * length (unitProxy 2 h) p.1 0 1)
    {K : ℝ≥0∞} (hT : ImageBound 2 h boundaryCircle K) : ImageBound 2 g boundaryCircle (K * k) := by
  refine P131.imageBound_scale P131.circle_ball hk0 hk fun T hKT F hF hFc n a ha ε hε => ?_
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ K + ENNReal.ofReal δ ≤ T := by
    obtain ⟨r, h1, h2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hKT |>.imp fun r h => h.2
    have hKr : K ≠ ⊤ := h1.ne_top
    have h3 : K.toReal < r := by
      rw [← ENNReal.toReal_ofReal (r := r) (by
        by_contra hr; rw [ENNReal.ofReal_of_nonpos (not_le.1 hr).le] at h1; exact not_lt_zero h1)]
      exact (ENNReal.toReal_lt_toReal hKr ENNReal.ofReal_ne_top).2 h1
    refine ⟨min ε (r - K.toReal), lt_min hε (sub_pos.2 h3), min_le_left _ _, le_trans ?_ h2.le⟩
    have h4 : K = ENNReal.ofReal K.toReal := (ENNReal.ofReal_toReal hKr).symm
    refine (add_le_add_left h4.le _).trans ?_
    rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg (lt_min hε (sub_pos.2 h3)).le]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith [min_le_right ε (r - K.toReal)]
  obtain ⟨v, hv, p, hp⟩ := hT F hF hFc n a ha δ hδ
  refine ⟨v, hv, p, fun i => ⟨(hp i).1, (hp i).2.1.trans_le hδ'.1, ?_⟩⟩
  refine le_trans ?_ (le_self_add : T * k ≤ _)
  refine (P129.weightedLength_len (M := k) (D' := unitProxy 2 h) fun a b ha hab hb => ?_).trans
    ((mul_le_mul_right ((hp i).2.2.trans hδ'.2) k).trans (mul_comm _ _).le)
  let r : InteriorPath (points dWin) := ⟨⟨P129.piece (p i).1 a b, by
    unfold P129.piece; exact (p i).1.continuous.comp (by fun_prop)⟩, fun t ht => (p i).2 _ (by
      have := mul_nonneg ht.1 (sub_nonneg.2 hab)
      have := mul_le_mul_of_nonneg_right ht.2 (sub_nonneg.2 hab)
      constructor <;> linarith)⟩
  have := hl r
  rwa [show length (unitProxy 2 g) r.1 0 1 = _ from P129.length_piece _ _ hab,
    show length (unitProxy 2 h) r.1 0 1 = _ from P129.length_piece _ _ hab] at this

end CriticalFK.P157
