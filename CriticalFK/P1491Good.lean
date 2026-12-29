import CriticalFK.P1491Goals

/-! P1491: from the statements with one constant (`MainSep`, `HelperSep`, `RimClose`) to `P579.MainGood`, `P579.HelperGood`; the offspring disk in use
along a converging sequence. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical BigOperators ENNReal NNReal
namespace CriticalFK.P1491
open I01 P579

section Sample
variable {red : Bool} {e : PassageCase} {r P : ℝ} {y : TargetedSample} {J : JoinedDisk y.main.1 y.main.2}
  {h : ST1.FlagSphere (ST1.representative J.sample.1).1.val → ST1.Sphere}

theorem used_split {b : ST1.FlagSphere (ST1.representative J.sample.1).1.val} (hb : b ∈ usedArc red e r y J univ) :
    b ∈ nearArc red e r P y J 6 ∨ b ∈ beyond red e r P y J 6 := arc_split _ _ _ hb

theorem MainSep.good {ε κ ε₂ ε' : ℝ} (H : MainSep red e r P y J h ε)
    (hR : e.hasHelper = true → RimClose red e r y J h κ ε₂) (h1 : κ ≤ ε') (h2 : κ ≤ ε/2) :
    MainGood red e r P y J h ε ε' (min ε₂ (min ε' (ε/2))) := by
  obtain ⟨h0, N, F, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := H
  refine ⟨h0, N, F, a1, a2, a3, a4, a5, a6, a7, a8, fun hh => ?_⟩
  obtain ⟨b1, b2, b3, b4, b5⟩ := a9 hh
  refine ⟨b1, b2, b3, fun x hx x' hx' hd => ?_⟩
  have d1 := hd.trans_le (min_le_left _ _)
  have d2 := hd.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have d3 := hd.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  by_cases hK : x ∈ (usedDisk red e r y J).cell
  · exact ⟨x, b4 ⟨hx, hK⟩, by rw [dist_comm]; exact d2⟩
  · obtain ⟨b, hb, hbd⟩ := hR hh x (a3 hx) hK x' hx' d1
    rcases used_split (P := P) hb with hb | hb
    · exact ⟨b, hb, by linarith⟩
    · have := b5 x hx b hb
      have := dist_triangle (h x) (h x') (h b)
      linarith

theorem HelperSep.good {ε κ ε₂ ε' : ℝ} (H : HelperSep red e r P y J h ε) (hP : 0 ≤ (e.regime.v : ℝ) * P)
    (hR : RimClose red e r y J h κ ε₂) (h1 : κ ≤ ε'/2) (h2 : κ ≤ ε) :
    HelperGood red e r P y J h ε ε' (min ε₂ (ε'/2)) := by
  obtain ⟨h0, h0', N, F, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := H
  refine ⟨h0, h0', N, F, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, fun x hx x' hx' => a11 x hx x' ?_, fun x hx x' hx' hK hd => ?_⟩
  · refine arc_mono _ _ (fun i hi => ?_) hx'
    have hi' : 8 * (e.regime.v : ℝ) * P < i := hi
    show 6 * (e.regime.v : ℝ) * P < i
    linarith
  · have d1 := hd.trans_le (min_le_left _ _)
    have d2 := hd.trans_le (min_le_right _ _)
    obtain ⟨b, hb, hbd⟩ := hR x' hx' hK x (a4 hx) (by rwa [dist_comm])
    rcases used_split (P := P) hb with hb | hb
    · refine ⟨b, hb, ?_⟩
      have := dist_triangle_left (h x') (h b) (h x)
      linarith
    · have := a11 x hx b hb
      linarith

theorem RimClose.anti {κ ε₂ ε₂' : ℝ} (H : RimClose red e r y J h κ ε₂) (h1 : ε₂' ≤ ε₂) : RimClose red e r y J h κ ε₂' :=
  fun x hx hK x' hx' hd => H x hx hK x' hx' (hd.trans_le h1)

theorem MainSep.anti {ε ε' : ℝ} (H : MainSep red e r P y J h ε) (h1 : ε' ≤ ε) : MainSep red e r P y J h ε' := by
  obtain ⟨h0, N, F, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := H
  refine ⟨h0, N, F, a1, a2, a3, a4, a5, a6, a7, fun x hx x' hx' => h1.trans (a8 x hx x' hx'), fun hh => ?_⟩
  obtain ⟨b1, b2, b3, b4, b5⟩ := a9 hh
  exact ⟨b1, fun x hx x' hx' => h1.trans (b2 x hx x' hx'), b3, b4, fun x hx x' hx' => h1.trans (b5 x hx x' hx')⟩

theorem HelperSep.anti {ε ε' : ℝ} (H : HelperSep red e r P y J h ε) (h1 : ε' ≤ ε) : HelperSep red e r P y J h ε' := by
  obtain ⟨h0, h0', N, F, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := H
  exact ⟨h0, h0', N, F, a1, a2, a3, a4, a5, a6, a7, a8, fun x hx x' hx' => h1.trans (a9 x hx x' hx'),
    fun x hx x' hx' => h1.trans (a10 x hx x' hx'), fun x hx x' hx' => h1.trans (a11 x hx x' hx')⟩

theorem state_zero : (drawnMain red y J).state 0 = Coloured.interiorAt red J := by
  unfold drawnMain drawTrace DrawnTrace.state
  cases y.trace.steps with
  | nil => rfl
  | cons a l =>
    simp only [embeddedRun]
    split_ifs <;> rfl

end Sample

theorem StartSep.anti {n : ℕ+} {M : ST1.Decorated n} {e : PassageCase} {r P : ℝ} {G : DrawnTrace M} {o : ℕ}
    {h : ST1.FlagSphere M.1.val → ST1.Sphere} {ε ε' : ℝ} (H : StartSep e r P G o h ε) (h1 : ε' ≤ ε) : StartSep e r P G o h ε' := by
  obtain ⟨h0, N, F, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := H
  exact ⟨h0, N, F, a1, a2, a3, a4, a5, a6, a7, a8, fun x hx x' hx' => h1.trans (a9 x hx x' hx'),
    fun x hx x' hx' => h1.trans (a10 x hx x' hx'), fun x hx x' hx' => h1.trans (a11 x hx x' hx')⟩

theorem LongRim.anti {n : ℕ+} {M : ST1.Decorated n} {D : EmbeddedDisk M} {h : ST1.FlagSphere M.1.val → ST1.Sphere} {c c' : ℝ}
    (H : LongRim D h c) (h1 : c' ≤ c) : LongRim D h c' := fun m =>
  let ⟨i, j, hi, hj, p, hp, q, hq, hd⟩ := H m; ⟨i, j, hi, hj, p, hp, q, hq, h1.trans hd⟩

theorem Wide.anti {n : ℕ+} {M : ST1.Decorated n} {D : EmbeddedDisk M} {h : ST1.FlagSphere M.1.val → ST1.Sphere} {c δ δ' : ℝ}
    (H : Wide D h c δ) (h1 : δ' ≤ δ) : Wide D h c δ' := fun S A B hS hA hB cA cB hs hA2 hB2 =>
  H S A B hS hA hB cA cB (fun p hp q hq => (hs p hp q hq).trans_le h1) hA2 hB2

section Used
variable {red : Bool} {e : PassageCase} {ρ : ℕ → ℝ} {w : ℕ → PalmSample × TargetedSample} {J : ∀ n, JoinedDisk (w n).2.main.1 (w n).2.main.2}
  {h : ∀ n, ST1.FlagSphere (ST1.representative (J n).sample.1).1.val → ST1.Sphere} {x : ℕ → ℕ} {s : ℝ} {X : S48.StepData} {view : ℂ → ST1.Sphere}
  {σ : ℕ → ℕ → ℕ} {θ : ℕ → ℕ} {j : ℕ} {c : S05.PinchDisk S05.D}

theorem used_eq (hσ : ∀ n, σ j (θ n) = ((w (θ n)).2.aperture e (ρ (θ n))).step) (n : ℕ) :
    usedDisk red e (ρ (θ n)) (w (θ n)).2 (J (θ n)) = (drawnMain red (w (θ n)).2 (J (θ n))).child (σ j (θ n)) := by
  rw [hσ]; rfl

theorem used_disc (H : Traced ρ (fun n => drawnMain red (w n).2 (J n)) x h s X view σ) (hθ : StrictMono θ) (hc : X.piece j = some c)
    (hσ : ∀ n, σ j (θ n) = ((w (θ n)).2.aperture e (ρ (θ n))).step) :
    Disc (fun n => (usedDisk red e (ρ (θ n)) (w (θ n)).2 (J (θ n))).cell) (fun n => h (θ n)) (view ∘ X.map j) := by
  simp only [used_eq hσ]
  exact (H.kid j c hc).1.comp hθ.tendsto_atTop

theorem used_follows (H : Traced ρ (fun n => drawnMain red (w n).2 (J n)) x h s X view σ) (hρ : Tendsto ρ atTop atTop) (hθ : StrictMono θ)
    (hc : X.piece j = some c) (hσ : ∀ n, σ j (θ n) = ((w (θ n)).2.aperture e (ρ (θ n))).step) :
    Follows (fun n => usedDisk red e (ρ (θ n)) (w (θ n)).2 (J (θ n))) (fun n => h (θ n)) (turnCurve view c) := by
  simp only [used_eq hσ]
  exact (H.follows_kid hρ hc).comp hθ.tendsto_atTop

theorem used_size (H : Traced ρ (fun n => drawnMain red (w n).2 (J n)) x h s X view σ) (hρ : Tendsto ρ atTop atTop) (hθ : StrictMono θ)
    (hc : X.piece j = some c) (hσ : ∀ n, σ j (θ n) = ((w (θ n)).2.aperture e (ρ (θ n))).step) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ((usedDisk red e (ρ (θ n)) (w (θ n)).2 (J (θ n))).filling.1 : ℝ) ≤ C * unitPerimeter (ρ (θ n)) := by
  simp only [used_eq hσ]
  refine ⟨(|c.perimeter| + 1) * (s + 1), hθ.tendsto_atTop.eventually (p := fun m => (((drawnMain red (w m).2 (J m)).child (σ j m)).filling.1 : ℝ) ≤
    (|c.perimeter| + 1) * (s + 1) * unitPerimeter (ρ m)) ?_⟩
  filter_upwards [H.jump j c hc 1 one_pos, H.size.eventually_lt_const (lt_add_one s), (unit_tendsto hρ).eventually_gt_atTop 0,
    (H.per_tendsto hρ).eventually_gt_atTop 0] with m h1 h2 h3 h4
  have h5 := (abs_lt.1 h1.2.2.1).2
  rw [div_lt_iff₀ h3] at h2
  have h6 := (div_lt_iff₀ h4).1 (show (((drawnMain red (w m).2 (J m)).child (σ j m)).filling.1 : ℝ) / (drawnMain red (w m).2 (J m)).trace.perimeter
    < |c.perimeter| + 1 by linarith [le_abs_self c.perimeter])
  calc _ ≤ _ := h6.le
    _ ≤ (|c.perimeter| + 1) * ((s + 1) * unitPerimeter (ρ m)) := by gcongr
    _ = _ := by ring

theorem used_rim (H : Traced ρ (fun n => drawnMain red (w n).2 (J n)) x h s X view σ) (hρ : Tendsto ρ atTop atTop) (hθ : StrictMono θ)
    (hc : X.piece j = some c) (hσ : ∀ n, σ j (θ n) = ((w (θ n)).2.aperture e (ρ (θ n))).step) {κ : ℝ} (hκ : 0 < κ) :
    ∃ ε₂ > 0, ∀ᶠ n in atTop, RimClose red e (ρ (θ n)) (w (θ n)).2 (J (θ n)) (h (θ n)) κ ε₂ := by
  have hF := used_follows H hρ hθ hc hσ
  obtain ⟨-, hS, hout⟩ := H.kid j c hc
  have hJ : S07.JordanJump c := by
    obtain ⟨-, -, -, -, -, hg, -⟩ := H.geometry
    exact piece_jordan hg hc
  have hR : ∀ u ∈ sphere (0:ℂ) 1, ∀ ε > 0, ∀ᶠ n in atTop, ∃ b ∈ usedArc red e (ρ (θ n)) (w (θ n)).2 (J (θ n)) univ,
      dist (h (θ n) b) ((view ∘ X.map j) u) < ε := by
    intro u hu ε hε
    have hu' : X.map j u ∈ c.image '' Icc 0 c.perimeter := by rw [← hS]; exact mem_image_of_mem _ hu
    obtain ⟨a, ha, hau⟩ := hu'
    have hq : a / c.perimeter ∈ Icc (0:ℝ) 1 := ⟨div_nonneg ha.1 hJ.1.le, div_le_one_of_le₀ ha.2 hJ.1.le⟩
    obtain ⟨t, ht, hte⟩ : ∃ t ∈ Icc (0:ℝ) 1, turnCurve view c t = (view ∘ X.map j) u := by
      by_cases hf : S48.forward c
      · refine ⟨_, hq, ?_⟩
        simp only [turnCurve, hf, ite_true, div_mul_cancel₀ _ hJ.1.ne', hau, Function.comp]
      · refine ⟨1 - a / c.perimeter, ⟨by linarith [hq.2], by linarith [hq.1]⟩, ?_⟩
        simp only [turnCurve, hf, Bool.false_eq_true, ite_false, sub_sub_cancel, div_mul_cancel₀ _ hJ.1.ne', hau, Function.comp]
    filter_upwards [hF.dense ht hε] with n ⟨i, hi, p, hp, hd⟩
    rw [← hte]
    exact ⟨p, mem_iUnion₂.2 ⟨i, ⟨hi, mem_univ _⟩, hp⟩, hd⟩
  have hO : ∀ a < 1, ∃ δ > 0, ∀ᶠ n in atTop, ∀ p ∈ {p | p ∈ (Coloured.interiorAt red (J (θ n))).cell ∧
      p ∉ (usedDisk red e (ρ (θ n)) (w (θ n)).2 (J (θ n))).cell}, ∀ u ∈ closedBall (0:ℂ) a, δ ≤ dist (h (θ n) p) ((view ∘ X.map j) u) := by
    intro a ha
    obtain ⟨δ, hδ, h3⟩ := hout a ha
    refine ⟨δ, hδ, (hθ.tendsto_atTop.eventually h3).mono fun n h4 p hp u hu => ?_⟩
    have hp2 : p ∉ (usedDisk red e (ρ (θ n)) (w (θ n)).2 (J (θ n))).cell := hp.2
    rw [used_eq hσ] at hp2
    exact h4 p (by rw [state_zero]; exact hp.1) hp2 u hu
  obtain ⟨ε₂, h1, h2⟩ := rim_near (used_disc H hθ hc hσ) hR hO hκ
  exact ⟨ε₂, h1, h2.mono fun n h3 p hp hK p' hp' hd => h3 p ⟨hp, hK⟩ p' hp' hd⟩

end Used
end CriticalFK.P1491
