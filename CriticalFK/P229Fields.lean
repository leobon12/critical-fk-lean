import CriticalFK.P223LengthEq
import CriticalFK.P100Child
import CriticalFK.P230Field
import CriticalFK.P229Track

/-! P229: two regions of two callers which are the same region of the sphere, inside the
window where the Liouville fields agree: their charts differ by an automorphism of the disk,
and so do the fields read in them. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P229
open S11 P223 MoT S05
open S04 (DiskAut autMap)
open P112 (Cht)

/-- Two charts of one region. -/
theorem comp_aut {Ω : Set ℂ} {F F' : ℂ → ℂ} (h : IsComponentChart Ω F) (h' : IsComponentChart Ω F') :
    ∃ θ : DiskAut, ∀ z ∈ Metric.ball (0 : ℂ) 1, F (autMap θ z) = F' z := by
  have hin : ∀ z ∈ Metric.ball (0 : ℂ) 1, F' z ∈ Ω := fun z hz => h'.2.mapsTo hz
  have hd : DifferentiableOn ℂ (fun z => inverseChart F (F' z)) (Metric.ball 0 1) :=
    (P104.inverse_diff h).comp h'.1 hin
  have hb : BijOn (fun z => inverseChart F (F' z)) (Metric.ball 0 1) (Metric.ball 0 1) := by
    refine ⟨fun z hz => (P112.inv_spec h (hin z hz)).1, fun z hz w hw e => ?_, fun y hy => ?_⟩
    · have h1 := congrArg F e
      simp only at h1
      rw [(P112.inv_spec h (hin z hz)).2, (P112.inv_spec h (hin w hw)).2] at h1
      exact h'.2.injOn hz hw h1
    · obtain ⟨z, hz, e⟩ := h'.2.surjOn (h.2.mapsTo hy)
      refine ⟨z, hz, h.2.injOn (P112.inv_spec h (hin z hz)).1 hy ?_⟩
      rw [(P112.inv_spec h (hin z hz)).2, e]
  obtain ⟨θ, hθ⟩ := P100.exists_aut_ball hd hb
  exact ⟨θ, fun z hz => by rw [← hθ hz]; exact (P112.inv_spec h (hin z hz)).2⟩

variable {q q₁ q₂ : QuantumChart} {D D₁ D₂ U : Window} {V V₁ V₂ : Set ℂ} {χ χ₁ χ₂ : ℂ → ℂ}

theorem fits_emb (h : Fits q D) : Emb q.embed :=
  ⟨q.continuous_embed, by have := h.2; rwa [cB_eq] at this⟩

theorem pulls_unit (h : Fits q D) {L : PlaneField}
    (hp : q.Pulls 2 L (S05.unitField 2 q.disk)) :
    restrictField (offPole q) (S05.unitField 2 q.disk) = chg 2 (offPole q) q.coord L := by
  have h1 := h.coord_conf
  refine P11.pullAdd_of_relation (b := corr 2 q.coord) h1 (h1.corr_cont 2) ?_
  have := hp.1
  rwa [show (fun z => 2 * Real.log ‖deriv q.coord z‖) = corr 2 q.coord from
    funext fun z => (corr_two _ z).symm] at this

/-- The field of a region in U, read from the plane. -/
theorem region_read (h : Fits q D) {L : PlaneField} (hp : q.Pulls 2 L (S05.unitField 2 q.disk))
    (hχ : Cht V χ) (hV : V ⊆ IGBlueprint.D) (hU : q.embed '' V ⊆ onSphere U) :
    Conf (q.coord ∘ χ) dWin U ∧ (∀ z ∈ IGBlueprint.D, pt (q.coord (χ z)) = q.embed (χ z)) ∧
      S05.unitField 2 (pulledDisk 2 q.disk χ) = chg 2 dWin (q.coord ∘ χ) (restrictField U L) := by
  have hc : Conf χ dWin dWin := P100.Cht.conf hχ hV
  have hin : ∀ z ∈ IGBlueprint.D, χ z ∈ V := fun z hz => hχ.bij.mapsTo hz
  have hs : ∀ z ∈ IGBlueprint.D, q.embed (χ z) ∈ onSphere U := fun z hz =>
    hU (mem_image_of_mem _ (hin z hz))
  have hoff : Conf χ dWin (offPole q) := ⟨hc.diff, hc.inj, fun z hz => by
    have hz' : z ∈ IGBlueprint.D := mem_D.2 (P88.mem_disk.1 hz)
    rw [points_offPole, poles_closed]
    exact ⟨hV (hin z hz'), ne_pole (hs z hz')⟩⟩
  have hO : offPole q ≤ dWin := fun z hz => by
    have hz : z ∈ points (offPole q) := hz
    rw [points_offPole] at hz; exact P88.mem_disk.2 (mem_D.1 hz.1)
  have h1 := h.coord_conf
  have h2 : Conf (q.coord ∘ χ) dWin ⊤ := h1.comp hoff
  have h3 : Conf (q.coord ∘ χ) dWin U := ⟨h2.diff, h2.inj, fun z hz =>
    (coord_eq (hs z (mem_D.2 (P88.mem_disk.1 hz)))).2⟩
  refine ⟨h3, fun z hz => (coord_eq (hs z hz)).1, ?_⟩
  rw [P104.unit_pulled 2 q.disk hc, ← S03S2.chg_rest 2 hoff hO, pulls_unit h hp,
    chg_comp 2 h1 hoff, S03S2.chg_rest 2 h3 le_top]

/-- **One region, two callers.** -/
theorem region_aut (h₁ : Fits q₁ D₁) (h₂ : Fits q₂ D₂) {L₁ L₂ : PlaneField}
    (p₁ : q₁.Pulls 2 L₁ (S05.unitField 2 q₁.disk)) (p₂ : q₂.Pulls 2 L₂ (S05.unitField 2 q₂.disk))
    (hL : restrictField U L₁ = restrictField U L₂) (c₁ : Cht V₁ χ₁) (c₂ : Cht V₂ χ₂)
    (hV₁ : V₁ ⊆ IGBlueprint.D) (hV₂ : V₂ ⊆ IGBlueprint.D)
    (e : q₁.embed '' V₁ = q₂.embed '' V₂) (hU : q₁.embed '' V₁ ⊆ onSphere U) :
    ∃ θ : DiskAut, (∀ z : ℂ, ‖z‖ ≤ 1 → q₁.embed (χ₁ (autMap θ z)) = q₂.embed (χ₂ z)) ∧
      S05.unitField 2 (pulledDisk 2 q₂.disk χ₂) =
        chg 2 dWin (autMap θ) (S05.unitField 2 (pulledDisk 2 q₁.disk χ₁)) := by
  obtain ⟨a1, b1, r1⟩ := region_read h₁ p₁ c₁ hV₁ hU
  obtain ⟨a2, b2, r2⟩ := region_read h₂ p₂ c₂ hV₂ (e ▸ hU)
  have key : ∀ {q : QuantumChart} {V : Set ℂ} {χ : ℂ → ℂ}, Conf (q.coord ∘ χ) dWin U → Cht V χ →
      (∀ z ∈ IGBlueprint.D, pt (q.coord (χ z)) = q.embed (χ z)) →
      IsComponentChart (pt ⁻¹' (q.embed '' V)) (q.coord ∘ χ) := by
    intro q V χ a c b
    have hb : points dWin = Metric.ball (0 : ℂ) 1 := P100.ball_eq
    have hb' : points dWin = IGBlueprint.D := hb
    refine ⟨by rw [← hb']; exact a.diff, fun z hz => ?_, by rw [← hb']; exact a.inj, fun w hw => ?_⟩
    · show pt (q.coord (χ z)) ∈ q.embed '' V
      rw [b z hz]; exact mem_image_of_mem _ (c.bij.mapsTo hz)
    · obtain ⟨v, hv, hw⟩ := hw
      obtain ⟨z, hz, rfl⟩ := c.bij.surjOn hv
      exact ⟨z, hz, OnePoint.coe_injective ((b z hz).trans hw)⟩
  obtain ⟨θ, hθ⟩ := comp_aut (key a1 c₁ b1) (by rw [e]; exact key a2 c₂ b2)
  refine ⟨θ, ?_, ?_⟩
  · have hO : ∀ z ∈ Metric.ball (0 : ℂ) 1, q₁.embed (χ₁ (autMap θ z)) = q₂.embed (χ₂ z) := fun z hz => by
      rw [← b1 _ (P100.aut_ball θ hz), ← b2 z hz]
      exact congrArg pt (hθ z hz)
    have k1 : ContinuousOn (fun z => q₁.embed (χ₁ (autMap θ z))) (Metric.closedBall 0 1) :=
      q₁.continuous_embed.comp_continuousOn (c₁.cont.comp (P100.aut_cont θ) fun z hz =>
        mem_closedBall_zero_iff.2 (P100.aut_le θ (mem_closedBall_zero_iff.1 hz)))
    have k2 : ContinuousOn (fun z => q₂.embed (χ₂ z)) (Metric.closedBall 0 1) :=
      q₂.continuous_embed.comp_continuousOn c₂.cont
    have k3 : EqOn (fun z => q₁.embed (χ₁ (autMap θ z))) (fun z => q₂.embed (χ₂ z))
        (Metric.closedBall 0 1) :=
      EqOn.of_subset_closure hO k1 k2 Metric.ball_subset_closedBall
        (by rw [closure_ball _ one_ne_zero])
    exact fun z hz => k3 (mem_closedBall_zero_iff.2 hz)
  · rw [r1, r2, chg_comp 2 a1 (P88.conf_aut θ), hL]
    exact S03S2.chg_congr' 2 (fun z hz => (hθ z (by rw [← P100.ball_eq]; exact hz)).symm) _

end CriticalFK.P229
