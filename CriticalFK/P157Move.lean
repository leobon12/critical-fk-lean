import CriticalFK.P129Wl
import CriticalFK.P132Pull
import CriticalFK.S06DefsImages

/-! P157: a bound for all images of the boundary (`ImageBound`) does not change when the field of
the disk is moved by an automorphism. Deterministic. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal
namespace CriticalFK.P157
open S04 S06 P129

variable {D D' : ℂ → ℂ → ℝ≥0∞} {w g : ℂ → ℝ≥0∞} {p : ℝ → ℂ} {φ : ℂ → ℂ}

lemma wl_piece_le {a b : ℝ} (hab : a ≤ b) : wl D' g (piece p a b) 0 1 ≤ wl D' g p a b := by
  rcases hab.lt_or_eq with h | rfl
  · have := wl_affine_le (D := D') (w := g) (p := p) (sub_pos.2 h) a 0 1
    have e : (fun t => p ((b - a) * t + a)) = piece p a b := by
      funext t; unfold piece; congr 1; ring
    rw [e] at this
    simpa using this
  · refine wl_le fun n t ht h0 hn => ?_
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) (sum_term_le n (fun _ => a) monotone_const le_rfl le_rfl)
    unfold term
    refine mul_le_mul' (le_iInf₂ fun u hu => ?_) ?_
    · refine (iInf₂_le (t i) ⟨le_rfl, ht (Nat.le_succ i)⟩).trans (le_of_eq ?_)
      simp only [piece, sub_self, mul_zero, add_zero]
      rw [le_antisymm hu.2 hu.1]
    · have := length_affine_le (D := D') (p := p) le_rfl a (t i) (t (i + 1))
      have e : piece p a a = fun _ => p a := by funext t; simp [piece]
      rw [e]
      simpa using this

lemma mul_wl_le {a b : ℝ} {W : ℂ → ℝ≥0∞} {k : ℝ≥0∞} (h : ∀ u ∈ Icc a b, k * g (p u) ≤ W (p u)) :
    k * wl D' g p a b ≤ wl D' W p a b := by
  unfold wl length
  simp only [ENNReal.mul_iSup]
  refine iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun h0 => iSup_le fun hn => ?_
  simp only [Complex.ofReal_re]
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun i hi => ?_).trans (sum_term_le (D := D') (w := W) (p := p) n t ht h0.ge hn.le)
  have hi := Finset.mem_range.1 hi
  unfold term
  rw [← mul_assoc]
  refine mul_le_mul' (le_iInf₂ fun u hu => ?_) le_rfl
  refine le_trans ?_ (h u ⟨(h0 ▸ ht (Nat.zero_le i)).trans hu.1, hu.2.trans (hn ▸ ht hi)⟩)
  gcongr
  exact iInf₂_le u hu

/-- The length rule for all paths gives the rule for weighted lengths. -/
theorem weighted_comp {U : Set ℂ}
    (hl : ∀ q : InteriorPath U, length D (φ ∘ q.1) 0 1 = weightedLength D' g q.1) (p : InteriorPath U) :
    weightedLength D w (φ ∘ p.1) ≤ weightedLength D' (fun z => w (φ z) * g z) p.1 := by
  rw [weightedLength_eq_wl, weightedLength_eq_wl]
  refine wl_le fun n t ht h0 hn => ?_
  refine le_trans (Finset.sum_le_sum fun i hi => ?_) (sum_wl_le n t ht h0.ge hn.le)
  have hi := Finset.mem_range.1 hi
  have m0 : 0 ≤ t i := h0 ▸ ht (Nat.zero_le i)
  have m1 : t (i + 1) ≤ 1 := hn ▸ ht hi
  have hab := ht (Nat.le_succ i)
  let q : InteriorPath U := ⟨⟨piece p.1 (t i) (t (i + 1)), by
    unfold piece; exact p.1.continuous.comp (by fun_prop)⟩, fun r hr => p.2 _ (by
      have := mul_nonneg hr.1 (sub_nonneg.2 hab)
      have := mul_le_mul_of_nonneg_right hr.2 (sub_nonneg.2 hab)
      constructor <;> linarith)⟩
  have e : length D (φ ∘ p.1) (t i) (t (i + 1)) = wl D' g (piece p.1 (t i) (t (i + 1))) 0 1 := by
    rw [← length_piece D (φ ∘ p.1) hab, ← weightedLength_eq_wl]
    exact hl q
  unfold term
  rw [e]
  refine (mul_le_mul_right (wl_piece_le hab) _).trans (mul_wl_le fun u hu => ?_)
  gcongr
  exact iInf₂_le (f := fun u (_ : u ∈ Icc (t i) (t (i + 1))) => w ((φ ∘ p.1) u)) u hu

/-- A path read through its values on `[0,1]`. -/
def clamp (φ : ℂ → ℂ) {U V : Set ℂ} (hc : ContinuousOn φ U) (hm : MapsTo φ U V) (p : InteriorPath U) : InteriorPath V :=
  ⟨⟨fun t => φ (p.1 (projIcc (0 : ℝ) 1 zero_le_one t)), hc.comp_continuous
    (p.1.continuous.comp (continuous_subtype_val.comp continuous_projIcc)) fun t => p.2 _ (projIcc (0 : ℝ) 1 zero_le_one t).2⟩,
    fun t _ => hm (p.2 _ (projIcc (0 : ℝ) 1 zero_le_one t).2)⟩

lemma clamp_eq (φ : ℂ → ℂ) {U V : Set ℂ} (hc : ContinuousOn φ U) (hm : MapsTo φ U V) (p : InteriorPath U) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (clamp φ hc hm p).1 t = (φ ∘ p.1) t := by
  change φ (p.1 (projIcc (0 : ℝ) 1 zero_le_one t)) = _
  rw [projIcc_of_mem _ ht]; rfl

theorem image_move {γ : ℝ} {h h₀ : StripField} {T : ℝ≥0∞} (hφ : Conf φ dWin dWin)
    (hc : ContinuousOn φ (Metric.closedBall 0 1)) (hm : MapsTo φ (Metric.closedBall 0 1) (Metric.closedBall 0 1))
    (hs : φ '' boundaryCircle = boundaryCircle)
    (hl : ∀ q : InteriorPath (points dWin), length (unitProxy γ h) (φ ∘ q.1) 0 1 =
      weightedLength (unitProxy γ h₀) (fun z => ENNReal.ofReal (‖deriv φ z‖ ^ chargeWeight γ)) q.1)
    (hT : ImageBound γ h₀ boundaryCircle T) : ImageBound γ h boundaryCircle T := by
  intro F hF hFc n a ha ε hε
  have hcF : ContinuousOn (F ∘ φ) (Metric.closedBall 0 1) := hFc.comp hc hm
  have ha' : ∀ i, a i ∈ (F ∘ φ) '' boundaryCircle := by rw [image_comp, hs]; exact ha
  obtain ⟨v, hv, p, hp⟩ := hT (F ∘ φ) (hF.comp hφ) hcF n a ha' ε hε
  have hcU : ContinuousOn φ (points dWin) := hφ.diff.continuousOn
  refine ⟨φ v, hφ.maps hv, fun i => clamp φ hcU hφ.maps (p i), fun i => ⟨?_, ?_, ?_⟩⟩
  · rw [clamp_eq φ hcU hφ.maps (p i) (by simp : (0 : ℝ) ∈ Icc (0 : ℝ) 1)]
    exact congrArg φ (hp i).1
  · rw [clamp_eq φ hcU hφ.maps (p i) (by simp : (1 : ℝ) ∈ Icc (0 : ℝ) 1)]
    exact (hp i).2.1
  · refine le_trans (le_of_eq ?_) ((weighted_comp (w := fun z => ENNReal.ofReal (‖deriv F z‖ ^ chargeWeight γ)) hl (p i)).trans (le_trans (le_of_eq ?_) (hp i).2.2))
    · rw [weightedLength_eq_wl, weightedLength_eq_wl]
      exact wl_congr fun u hu => clamp_eq φ hcU hφ.maps (p i) hu
    · refine P131.weightedLength_congr _ (p i) fun z hz => ?_
      have d1 : DifferentiableAt ℂ φ z := (hφ.diff z hz).differentiableAt (dWin.isOpen.mem_nhds hz)
      have d2 : DifferentiableAt ℂ F (φ z) := (hF.diff _ (hφ.maps hz)).differentiableAt (dWin.isOpen.mem_nhds (hφ.maps hz))
      rw [deriv_comp z d2 d1, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
        ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]

end CriticalFK.P157
