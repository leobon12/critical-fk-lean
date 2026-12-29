import CriticalFK.P1491Assembly
import CriticalFK.P1490

/-! P1491: assembly of `P579.GapHelper` from limits (`MainLimit`, `StartLimit`), extraction (`Caught`), the law of the disk in
use (`InnerLaw`) and the comparison of its two charts (`Compare`). -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical BigOperators ENNReal NNReal
namespace CriticalFK.P1491
open I01 P579

/-! ### The inner half -/

/-- `w'` is a sample whose main disk is the disk in use of `y`, with the same inner exploration, in which begin and end are separated. -/
def PartnerOf (red : Bool) (e : PassageCase) (r c κ : ℝ) (y : TargetedSample) (w' : PalmSample × TargetedSample) : Prop :=
  IsCore e r y w'.2 ∧ ∃ (J' : JoinedDisk w'.2.main.1 w'.2.main.2) (h' : ST1.FlagSphere (ST1.representative J'.sample.1).1.val → ST1.Sphere),
    Coloured.joinedAt red w'.2.main.2 = some J' ∧ ChartFor red w'.1 w'.2 J' h' ∧
    Wide (Coloured.interiorAt red J') h' c κ ∧ LongRim (Coloured.interiorAt red J') h' c ∧
    StartSep e r (unitPerimeter r) (drawnMain red w'.2 J') (coreSlot e r y) h' c

/-- The regular samples with a partner. -/
def RegP (red : Bool) (e : PassageCase) (c κ r : ℝ) (w : PalmSample × TargetedSample) (_ : Unit) : Prop :=
  Tested e r (unitPerimeter r) w.2 ∧ ∃ w', PartnerOf red e r c κ w.2 w'

theorem start_eventual (hS : StartLimit) (hd : Drawing) {red : Bool} {d : ℕ} {e : PassageCase} (he : e.Valid d) (hh : e.hasHelper = true) :
    Eventual red (fun r w (y : TargetedSample) => Tested e r (unitPerimeter r) y ∧ IsCore e r y w.2) fun r w J h y ε =>
      StartSep e r (unitPerimeter r) (drawnMain red w.2 J) (coreSlot e r y) h ε := by
  intro ρ hρ w J h y hT _ hJ hC s X view σ H
  obtain ⟨θ, hθ, N, F, hSt⟩ := hS hd red d e he hh ρ hρ y w J h (fun n => (hT n).1) (fun n => (hT n).2) hJ hC s X view σ H
  obtain ⟨ε, hε, h1⟩ := start_sep (H.disc.comp hθ.tendsto_atTop) hSt
  exact ⟨ε, hε, hθ.tendsto_atTop.frequently (p := fun m => StartSep e (ρ m) (unitPerimeter (ρ m)) (drawnMain red (w m).2 (J m))
    (coreSlot e (ρ m) (y m)) (h m) ε) h1.frequently⟩

theorem trace_perimeter (y : TargetedSample) : y.trace.perimeter = y.main.1 := rfl

theorem long_eventual {red : Bool} : Eventual red (fun _ _ (_ : Unit) => True) fun _ _ J h _ ε => LongRim (Coloured.interiorAt red J) h ε := by
  intro ρ hρ w J h _ _ _ _ _ s X view σ H
  obtain ⟨c, hc, h1⟩ := (H.follows_whole hρ fun n => by rw [state_zero]; rfl).longRim
  simp only [state_zero] at h1
  exact ⟨c, hc, h1.frequently⟩

theorem wide_eventual {red : Bool} {c : ℝ} (hc : 0 < c) :
    Eventual red (fun _ _ (_ : Unit) => True) fun _ _ J h _ ε => Wide (Coloured.interiorAt red J) h c ε := by
  intro ρ _ w J h _ _ _ _ _ s X view σ H
  obtain ⟨δ, hδ, h1⟩ := H.disc.wide hc
  simp only [state_zero] at h1
  exact ⟨δ, hδ, h1.frequently⟩

theorem partner_arith (C₁ C₂ η : ℝ≥0) :
    C₁ * (C₂ * (4 * (η/(16*(C₁+1)*(C₂+1)))) + η/(4*(C₁+1))) + η/2 ≤ η := by
  have q1 : C₁ * (η/(4*(C₁+1))) ≤ η/4 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    calc C₁ * η * 4 ≤ (C₁ + 1) * η * 4 := by gcongr; exact le_self_add
      _ = _ := by ring
  have q2 : C₁ * (C₂ * (4 * (η/(16*(C₁+1)*(C₂+1))))) ≤ η/4 := by
    rw [show C₁ * (C₂ * (4 * (η/(16*(C₁+1)*(C₂+1))))) = (4 * C₁ * C₂ * η)/(16*(C₁+1)*(C₂+1)) by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    calc 4 * C₁ * C₂ * η * 4 ≤ 4 * (C₁+1) * (C₂+1) * η * 4 := by gcongr <;> exact le_self_add
      _ = _ := by ring
  calc _ = C₁ * (C₂ * (4 * (η/(16*(C₁+1)*(C₂+1))))) + C₁ * (η/(4*(C₁+1))) + η/2 := by ring
    _ ≤ η/4 + η/4 + η/2 := by gcongr
    _ = η := by ring

theorem small_four {α : Type*} [MeasurableSpace α] {μ : Measure α} {S A B C D : Set α} {η : ℝ≥0} (h : S ⊆ (A ∪ B) ∪ (C ∪ D))
    (hA : μ A ≤ η) (hB : μ B ≤ η) (hC : μ C ≤ η) (hD : μ D ≤ η) : μ S ≤ (4 * η : ℝ≥0) :=
  (measure_mono h).trans ((measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans (add_le_add hA hB))
    ((measure_union_le _ _).trans (add_le_add hC hD))).trans (le_of_eq (by push_cast; ring))))

/-- Cores of a regular sample without partner. -/
def Lonely (red : Bool) (e : PassageCase) (r c κ : ℝ) : Set TargetedSample :=
  {y' | ∃ y, Tested e r (unitPerimeter r) y ∧ IsCore e r y y' ∧ ∀ z', ¬ PartnerOf red e r c κ y (z', y')}

theorem lonely_cover {red : Bool} {e : PassageCase} {r c₁ c₂ κ : ℝ} : (Prod.snd ⁻¹' Lonely red e r (min c₁ c₂) κ : Set (PalmSample × TargetedSample)) ⊆
    ({w | ¬ ∃ J h, Coloured.joinedAt red w.2.main.2 = some J ∧ ChartFor red w.1 w.2 J h} ∪
      Fails red (fun r w (y : TargetedSample) => Tested e r (unitPerimeter r) y ∧ IsCore e r y w.2)
        (fun r w J h y ε => StartSep e r (unitPerimeter r) (drawnMain red w.2 J) (coreSlot e r y) h ε) r c₁) ∪
    (Fails red (fun _ _ (_ : Unit) => True) (fun _ _ J h _ ε => LongRim (Coloured.interiorAt red J) h ε) r c₂ ∪
      Fails red (fun _ _ (_ : Unit) => True) (fun _ _ J h _ ε => Wide (Coloured.interiorAt red J) h (min c₁ c₂) ε) r κ) := by
  rintro ⟨z', y'⟩ ⟨y, hy, hcore, hno⟩
  by_cases hJ : ∃ J h, Coloured.joinedAt red y'.main.2 = some J ∧ ChartFor red z' y' J h
  · obtain ⟨J, h, hJ, hCh⟩ := hJ
    by_contra hcon
    rw [mem_union, mem_union, mem_union, not_or, not_or, not_or] at hcon
    refine hno z' ⟨hcore, J, h, hJ, hCh, ?_, ?_, ?_⟩
    · by_contra q; exact hcon.2.2 ⟨J, h, (), hJ, hCh, trivial, q⟩
    · by_contra q; exact hcon.2.1 ⟨J, h, (), hJ, hCh, trivial, fun q' => q (LongRim.anti q' (min_le_right _ _))⟩
    · by_contra q; exact hcon.1.2 ⟨J, h, y, hJ, hCh, ⟨hy, hcore⟩, fun q' => q (StartSep.anti q' (min_le_left _ _))⟩
  · exact .inl (.inl hJ)

/-- **Most regular samples have a partner**, with constants which do not depend on the scale. -/
theorem partner_small (hd : Drawing) (hC : ∀ (red : Bool) (d : ℕ) (e : PassageCase) (δ : TargetedDesign), e.Valid d → δ.Valid → Caught red e δ)
    (hS : StartLimit) (hI : InnerLaw) {red : Bool} {d : ℕ} {e : PassageCase} {δ : TargetedDesign} (he : e.Valid d) (hh : e.hasHelper = true)
    (hδ : δ.Valid) {η : ℝ≥0} (hη : 0 < η) : ∃ c > 0, ∃ κ > 0, ∀ᶠ r : ℝ in atTop,
      pairedLaw red e δ r (unitPerimeter r) {w | Tested e r (unitPerimeter r) w.2 ∧ ¬ ∃ w', PartnerOf red e r c κ w.2 w'} ≤ η := by
  obtain ⟨δ', hδ', C₁, h1⟩ := hI red d e δ he hh hδ (η/2) (by positivity)
  obtain ⟨-, hch, hlaw⟩ := P1490.GapLaw_of red d e δ' he hδ'
  obtain ⟨C₂, h2⟩ := hlaw (η/(4*(C₁+1))) (by positivity)
  have h0 : 0 < η/(16*(C₁+1)*(C₂+1)) := by positivity
  obtain ⟨c₁, hc₁, g1⟩ := tight (Q := fun r w J h y ε => StartSep e r (unitPerimeter r) (drawnMain red w.2 J) (coreSlot e r y) h ε)
    (hC red d e δ' he hδ') (fun r w J h i ε ε' hle H => StartSep.anti H hle) (start_eventual hS hd he hh) h0
  obtain ⟨c₂, hc₂, g2⟩ := tight (Q := fun _ _ J h _ ε => LongRim (Coloured.interiorAt red J) h ε)
    (hC red d e δ' he hδ') (fun r w J h i ε ε' hle H => LongRim.anti H hle) long_eventual h0
  have hc : 0 < min c₁ c₂ := lt_min hc₁ hc₂
  obtain ⟨κ, hκ, g3⟩ := tight (Q := fun _ _ J h _ ε => Wide (Coloured.interiorAt red J) h (min c₁ c₂) ε)
    (hC red d e δ' he hδ') (fun r w J h i ε ε' hle H => Wide.anti H hle) (wide_eventual hc) h0
  refine ⟨min c₁ c₂, hc, κ, hκ, ?_⟩
  filter_upwards [h1, h2, hch _ h0, g1, g2, g3] with r k1 k2 k0 m1 m2 m3
  have hS4 := small_four lonely_cover k0 m1 m2 m3
  have hsub : {w : PalmSample × TargetedSample | Tested e r (unitPerimeter r) w.2 ∧ ¬ ∃ w', PartnerOf red e r (min c₁ c₂) κ w.2 w'} ⊆
      {w | Tested e r (unitPerimeter r) w.2 ∧ ∀ y', IsCore e r w.2 y' → y' ∈ Lonely red e r (min c₁ c₂) κ} := fun w hw =>
    ⟨hw.1, fun y' hy' => ⟨w.2, hw.1, hy', fun z' hz' => hw.2 ⟨_, hz'⟩⟩⟩
  refine (measure_mono hsub).trans ((k1 _).trans ((add_le_add_left (mul_le_mul_right ((k2 _).trans
    (add_le_add_left (mul_le_mul_right hS4 _) _)) _) _).trans ?_))
  exact_mod_cast partner_arith C₁ C₂ η

theorem helper_eventual (hL : MainLimit) (hK : Compare) (hd : Drawing) {red : Bool} {d : ℕ} {e : PassageCase} (he : e.Valid d)
    (hh : e.hasHelper = true) {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) :
    Eventual red (RegP red e c κ) fun r w J h _ ε => HelperSep red e r (unitPerimeter r) w.2 J h ε := by
  intro ρ hρ w J h _ hT hτ hJ hC s X view σ H
  obtain ⟨θ, hθ, hj, -⟩ := hL hd red d e he ρ hρ w J h (fun n => (hT n).1) hτ hJ hC s X view σ H
  obtain ⟨j, b, hb, hσ⟩ := hj hh
  choose w' hcore J' h' hJ' hC' hW hR hSt using fun n => (hT n).2
  have hDs := used_disc H hθ hb hσ
  have hFo := used_follows H hρ hθ hb hσ
  obtain ⟨ε, hε, h1⟩ := hK hd red d e he hh c hc κ hκ (ρ ∘ θ) (hρ.comp hθ.tendsto_atTop) (fun n => w (θ n)) (fun n => w' (θ n))
    (fun n => J (θ n)) (fun n => h (θ n)) (fun n => J' (θ n)) (fun n => h' (θ n)) _ _ (fun n => (hT (θ n)).1) (fun n => hcore (θ n))
    (fun n => hJ (θ n)) (fun n => hC (θ n)) (fun n => hJ' (θ n)) (fun n => hC' (θ n)) hDs hFo
    (fun n => hW (θ n)) (fun n => hR (θ n)) (fun n => hSt (θ n))
  exact ⟨ε, hε, hθ.tendsto_atTop.frequently (p := fun m => HelperSep red e (ρ m) (unitPerimeter (ρ m)) (w m).2 (J m) (h m) ε) h1.frequently⟩

theorem helper_of (hd : Drawing) (hC : ∀ (red : Bool) (d : ℕ) (e : PassageCase) (δ : TargetedDesign), e.Valid d → δ.Valid → Caught red e δ)
    (hL : MainLimit) (hS : StartLimit) (hI : InnerLaw) (hK : Compare) (red : Bool) (d : ℕ) (e : PassageCase) (δ : TargetedDesign)
    (he : e.Valid d) (hh : e.hasHelper = true) (hδ : δ.Valid) :
    TightGood red e δ fun r P y J h => HelperGood red e r P y J h := by
  intro η hη
  have hη2 : 0 < η/2 := half_pos hη
  have hη4 : 0 < η/2/2 := half_pos hη2
  obtain ⟨c, hc, κ, hκ, h0⟩ := partner_small hd hC hS hI he hh hδ hη4
  obtain ⟨ε₁, hε₁, h1⟩ := tight (Q := fun r w J h _ ε => HelperSep red e r (unitPerimeter r) w.2 J h ε) (hC red d e δ he hδ)
    (fun r w J h i ε ε' hle H => HelperSep.anti H hle) (helper_eventual hL hK hd he hh hc hκ) hη4
  refine ⟨ε₁, hε₁, fun ε' hε' => ?_⟩
  have hκ' : 0 < min (ε'/2) ε₁ := lt_min (half_pos hε') hε₁
  obtain ⟨ε₂, hε₂, h2⟩ := tight (Q := fun r w J h _ ε => RimClose red e r w.2 J h (min (ε'/2) ε₁) ε) (hC red d e δ he hδ)
    (fun r w J h i ε ε' hle H => RimClose.anti H hle) (rim_eventual hL hd he hh hκ') hη2
  refine ⟨min ε₂ (ε'/2), lt_min hε₂ (half_pos hε'), ?_⟩
  filter_upwards [h0, h1, h2, eventually_gt_atTop 1] with r g0 g1 g2 hr
  refine small_two (fun w hw => ?_) (small_two subset_rfl g0 g1) g2
  obtain ⟨hw1, hw2⟩ := hw
  push Not at hw2
  obtain ⟨J, h, hJ, hCh, hbad⟩ := hw2
  by_contra hcon
  simp only [mem_union, not_or] at hcon
  have q0 : ∃ w', PartnerOf red e r c κ w.2 w' := by
    by_contra q; exact hcon.1.1 ⟨hw1, q⟩
  have q1 : HelperSep red e r (unitPerimeter r) w.2 J h ε₁ := by
    by_contra q; exact hcon.1.2 ⟨J, h, (), hJ, hCh, ⟨hw1, q0⟩, q⟩
  have q2 : RimClose red e r w.2 J h (min (ε'/2) ε₁) ε₂ := by
    by_contra q; exact hcon.2 ⟨J, h, (), hJ, hCh, hw1, q⟩
  have hv : (0:ℝ) < e.regime.v := by exact_mod_cast he.1.2.2.2.2.1
  exact hbad (q1.good (mul_nonneg hv.le (unit_pos hr).le) q2 (min_le_left _ _) (min_le_right _ _))

end CriticalFK.P1491
