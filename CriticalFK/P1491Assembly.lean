import CriticalFK.P1491Good

/-! P1491: assembly of `P579.GapMain` from the main limit (`MainLimit`) and the extraction (`Caught`). -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical BigOperators ENNReal NNReal
namespace CriticalFK.P1491
open I01 P579

/-- The regular samples. -/
def Reg (e : PassageCase) (r : ℝ) (w : PalmSample × TargetedSample) (_ : Unit) : Prop := Tested e r (unitPerimeter r) w.2

theorem main_eventual (hL : MainLimit) (hd : Drawing) {red : Bool} {d : ℕ} {e : PassageCase} (he : e.Valid d) :
    Eventual red (Reg e) fun r w J h _ ε => MainSep red e r (unitPerimeter r) w.2 J h ε := by
  intro ρ hρ w J h _ hT hτ hJ hC s X view σ H
  obtain ⟨θ, hθ, hh, N, F, hS⟩ := hL hd red d e he ρ hρ w J h hT hτ hJ hC s X view σ H
  have hv : 0 < e.regime.v := he.1.2.2.2.2.1
  have hρθ := hρ.comp hθ.tendsto_atTop
  have hP : ∀ᶠ n in atTop, 0 < unitPerimeter (ρ (θ n)) := (unit_tendsto hρθ).eventually_gt_atTop 0
  have hD : Disc (fun n => (Coloured.interiorAt red (J (θ n))).cell) (fun n => h (θ n)) view := by
    have h0 := H.disc.comp hθ.tendsto_atTop
    simpa only [state_zero] using h0
  have arcs : ∀ {a b : ℝ}, a < b → e.hasHelper = true →
      Apart2 (fun n => nearArc red e (ρ (θ n)) (unitPerimeter (ρ (θ n))) (w (θ n)).2 (J (θ n)) a)
        (fun n => beyond red e (ρ (θ n)) (unitPerimeter (ρ (θ n))) (w (θ n)).2 (J (θ n)) b) (fun n => h (θ n)) := by
    intro a b hab hh'
    obtain ⟨j, c, hc, hσ⟩ := hh hh'
    obtain ⟨C, hCs⟩ := used_size H hρ hθ hc hσ
    have hv' : (0:ℝ) < e.regime.v := by exact_mod_cast hv
    exact (used_follows H hρ hθ hc hσ).arcs hP hCs _ (show a * (e.regime.v : ℝ) < b * e.regime.v by gcongr)
  obtain ⟨ε, hε, h1⟩ := main_sep hD hv hρθ (fun n => (hC (θ n)).cont) hS (arcs (by norm_num)) (arcs (by norm_num))
  exact ⟨ε, hε, hθ.tendsto_atTop.frequently (p := fun m => MainSep red e (ρ m) (unitPerimeter (ρ m)) (w m).2 (J m) (h m) ε) h1.frequently⟩

theorem rim_eventual (hL : MainLimit) (hd : Drawing) {red : Bool} {d : ℕ} {e : PassageCase} (he : e.Valid d) (hh : e.hasHelper = true)
    {κ : ℝ} (hκ : 0 < κ) : Eventual red (Reg e) fun r w J h _ ε => RimClose red e r w.2 J h κ ε := by
  intro ρ hρ w J h _ hT hτ hJ hC s X view σ H
  obtain ⟨θ, hθ, hj, -⟩ := hL hd red d e he ρ hρ w J h hT hτ hJ hC s X view σ H
  obtain ⟨j, c, hc, hσ⟩ := hj hh
  obtain ⟨ε, hε, h1⟩ := used_rim H hρ hθ hc hσ hκ
  exact ⟨ε, hε, hθ.tendsto_atTop.frequently (p := fun m => RimClose red e (ρ m) (w m).2 (J m) (h m) κ ε) h1.frequently⟩

/-- Two small events cover the bad samples. -/
theorem small_two {α : Type*} [MeasurableSpace α] {μ : Measure α} {S A B : Set α} {η : ℝ≥0} (h : S ⊆ A ∪ B)
    (hA : μ A ≤ (η/2 : ℝ≥0)) (hB : μ B ≤ (η/2 : ℝ≥0)) : μ S ≤ η :=
  (measure_mono h).trans ((measure_union_le _ _).trans ((add_le_add hA hB).trans (by rw [← ENNReal.coe_add, add_halves])))

theorem main_of (hd : Drawing) (hC : ∀ (red : Bool) (d : ℕ) (e : PassageCase) (δ : TargetedDesign), e.Valid d → δ.Valid → Caught red e δ)
    (hL : MainLimit) (red : Bool) (d : ℕ) (e : PassageCase) (δ : TargetedDesign) (he : e.Valid d) (hδ : δ.Valid) :
    TightGood red e δ fun r P y J h => MainGood red e r P y J h := by
  intro η hη
  have hη2 : 0 < η/2 := half_pos hη
  obtain ⟨ε₁, hε₁, h1⟩ := tight (Q := fun r w J h _ ε => MainSep red e r (unitPerimeter r) w.2 J h ε) (hC red d e δ he hδ)
    (fun r w J h i ε ε' hle H => MainSep.anti H hle) (main_eventual hL hd he) hη2
  refine ⟨ε₁, hε₁, fun ε' hε' => ?_⟩
  have hκ : 0 < min ε' (ε₁/2) := lt_min hε' (half_pos hε₁)
  by_cases hh : e.hasHelper = true
  · obtain ⟨ε₂, hε₂, h2⟩ := tight (Q := fun r w J h _ ε => RimClose red e r w.2 J h (min ε' (ε₁/2)) ε) (hC red d e δ he hδ)
      (fun r w J h i ε ε' hle H => RimClose.anti H hle) (rim_eventual hL hd he hh hκ) hη2
    refine ⟨min ε₂ (min ε' (ε₁/2)), lt_min hε₂ hκ, ?_⟩
    filter_upwards [h1, h2] with r g1 g2
    refine small_two (fun w hw => ?_) g1 g2
    obtain ⟨hw1, hw2⟩ := hw
    push Not at hw2
    obtain ⟨J, h, hJ, hCh, hbad⟩ := hw2
    by_contra hcon
    rw [mem_union, not_or] at hcon
    have q1 : MainSep red e r (unitPerimeter r) w.2 J h ε₁ := by
      by_contra q; exact hcon.1 ⟨J, h, (), hJ, hCh, hw1, q⟩
    have q2 : RimClose red e r w.2 J h (min ε' (ε₁/2)) ε₂ := by
      by_contra q; exact hcon.2 ⟨J, h, (), hJ, hCh, hw1, q⟩
    exact hbad (q1.good (fun _ => q2) (min_le_left _ _) (min_le_right _ _))
  · refine ⟨min 1 (min ε' (ε₁/2)), lt_min one_pos hκ, ?_⟩
    filter_upwards [h1] with r g1
    refine (measure_mono fun w hw => ?_).trans (g1.trans (by exact_mod_cast (half_le_self hη.le)))
    obtain ⟨hw1, hw2⟩ := hw
    push Not at hw2
    obtain ⟨J, h, hJ, hCh, hbad⟩ := hw2
    refine ⟨J, h, (), hJ, hCh, hw1, fun q1 => hbad (q1.good (fun h' => absurd h' hh) (min_le_left _ _) (min_le_right _ _))⟩

end CriticalFK.P1491
