import CriticalFK.P226Zone
import IGBlueprint.Lib.N72_8FinGorTwE

/-!
# P226: two ordinary paths go on together

`Strand`: the path of a sample of the carrier in the chart which remains after the set `T`. `go_on`: two strands in two domains which
agree near a common point (through the chart change `M`), with the same past there and the same field, go on together after every
common time at which the past since the restart stays in the common ball. At `k = 4` turning does not change the field.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real ComplexConjugate ComplexOrder

namespace CriticalFK.P226

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N27_4Fin (Plate)
open IGBlueprint.Lib.N59_2Fin (isOpen_uh)
open IGBlueprint.Lib.N72_8Fin (Loc loc_trans_conj loc_trans_eq loc_trans_real loc_trans_diff loc_trans_deriv loc_im_sign loc_trans_inj loc_trans_lift)
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N62_4 (DiskRadii diskRadiiNest)
open QuantumZipper (Hbar)

variable {M : ℂ → ℂ} {η : ℂ → ℝ} {a₀ a b : ℂ} {ρ : ℝ} {T T' : Set ℂ} {fA fB : ℂ → ℂ} {θA θB : ℂ → ℝ} {O : Set ℂ}

theorem chi_four : chi 4 = 0 := by
  unfold chi QuantumZipper.chiC
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- **The field in the coordinate change.** -/
theorem zone_field (hM : Patch M η a₀ ρ) (hA : Plate fA θA) (hB : Plate fB θB) (hU : Over (M ∘ fA) fB (zn fA a₀ ρ O)) {gA gB : HField}
    (hg : restrictField (upWin (isOpen_ball (x := a₀) (ε := ρ))) gA = coordField (upWin isOpen_ball) M η (chi 4) gB) (μ : ℂ → ℝ) :
    restrictField (upWin (zn_open (a₀ := a₀) (ρ := ρ) (O := O) hA)) (coordField hWin fA θA (chi 4) gA) =
      coordField (upWin (zn_open (a₀ := a₀) (ρ := ρ) (O := O) hA)) (N59_1Fin.trans (M ∘ fA) fB) μ (chi 4) (coordField hWin fB θB (chi 4) gB) := by
  set W := upWin (zn_open (a₀ := a₀) (ρ := ρ) (O := O) hA) with hW
  have hL := zone_loc (O := O) hM hA
  have hle : W ≤ hWin := fun z hz => hz.2
  have hm : MapsTo fA (points W) (points (upWin (isOpen_ball (x := a₀) (ε := ρ)))) := fun z hz => ⟨zn_ball hz.1 (H_sub hz.2), hA.up hz.2⟩
  have hH : points W ⊆ H := fun z hz => hz.2
  have hP : MapsTo (N59_1Fin.trans (M ∘ fA) fB) (points W) (points hWin) := fun z hz => trans_mem hU hz.1 hz.2
  have h1 : restrictField W (coordField hWin fA θA (chi 4) gA) = coordField W fA θA (chi 4) gA :=
    N21_2.restrictField_pullAdd (U := hWin) hle hA.hol hA.inj hA.up (continuousOn_const.mul hA.lift.1) gA
  have hμ : ∀ (μ μ' : ℂ → ℝ) (h : HField), coordField W (N59_1Fin.trans (M ∘ fA) fB) μ (chi 4) h = coordField W (N59_1Fin.trans (M ∘ fA) fB) μ' (chi 4) h := by
    intro μ μ' h; unfold coordField; simp only [chi_four, neg_zero, zero_mul]
  rw [h1, ← N14_1.coordField_restrict_ambient (M := upWin (isOpen_ball (x := a₀) (ε := ρ))) (fun z hz => hz.2) (chi 4) (hA.hol.mono hH) (hA.inj.mono hH) hm
    (hA.lift.1.mono hH) gA, hg, hμ μ (fun z => η (fA z) + θA z - θB (N59_1Fin.trans (M ∘ fA) fB z))]
  refine (N14_1.coordField_comp_on (U := hWin) (V := upWin (isOpen_ball (x := a₀) (ε := ρ))) (W := W) (j := M ∘ fA)
    (c := fun z => η (fA z) + θA z) (chi 4)
    (hM.diff.mono fun z hz => hz.1) (hM.inj.mono fun z hz => hz.1) (fun z hz => hM.up z hz.1 hz.2) hM.lift.1 (hA.hol.mono hH) (hA.inj.mono hH) hm
    (hA.lift.1.mono hH) (fun z _ => rfl) (fun z _ => rfl) gB).trans ?_
  exact (N14_1.coordField_comp_on (U := hWin) (V := hWin) (W := W) (chi 4) hB.hol hB.inj hB.up hB.lift.1
    ((loc_trans_diff hL hB hU).mono fun z (hz : z ∈ zn fA a₀ ρ O ∩ H) => hz.1)
    ((loc_trans_inj hL hB hU).mono fun z (hz : z ∈ zn fA a₀ ρ O ∩ H) => hz.1) hP (loc_trans_lift hL hB hU).1
    (fun z (hz : z ∈ zn fA a₀ ρ O ∩ H) => loc_trans_eq hL hB hU hz.1 (H_sub hz.2)) (fun z _ => by ring) gB).symm

/-- The path of a sample in the chart `f` of what remains after `T`; the tip is `a`. -/
structure Strand (C : Set Sample) (g : HField) (T : Set ℂ) (a : ℂ) (f : ℂ → ℂ) (θ : ℂ → ℝ) (w : Word) (c : Curve) (F : SphereMap) : Prop where
  slit : Slit 0 T a f θ
  mem : (w, (c, coordField hWin f θ (chi 4) g)) ∈ C
  start : c.start = pt 0
  sub : c.trace ⊆ closure half
  eq : ∀ z ∈ Hbar, F (pt z) = pt (f z)
  cont : ContinuousOn F (closure half)
  marks : ∀ x ∈ w.marks, x ≠ 0 → f x ∈ T

variable {C : Set Sample} {G : ∀ i : DiskRadii, Word × Fld (diskRadiiNest i).middle.inside → Curve}
  {Q : ∀ _ : DiskRadii, (ℕ → ℝ) × Curve → Curve} {E : ∀ i : DiskRadii, (ℕ → ℝ) × HField → Fld (diskRadiiNest i).middle.inside}
  {gA gB : HField} {w₁ w₂ : Word} {c₁ c₂ : Curve} {F₁ F₂ : SphereMap}

theorem val_mem {c : Curve} (hc : c.trace ⊆ closure half) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (hp : c.run s ≠ pole) :
    value (c.run s) ∈ Hbar ∧ pt (value (c.run s)) = c.run s := by
  have h := N17_2Chart.pt_value hp
  exact ⟨N1_1.mem_closure_half (by rw [h]; exact hc (mem_image_of_mem _ ⟨h0, h1⟩)), h⟩

/-- **Two strands go on together.** -/
theorem go_on (hC : Loaded 4 C G Q E) (RA : Strand C gA T a fA θA w₁ c₁ F₁) (RB : Strand C gB T' b fB θB w₂ c₂ F₂) (hM : Patch M η a₀ ρ)
    (hg : restrictField (upWin (isOpen_ball (x := a₀) (ε := ρ))) gA = coordField (upWin isOpen_ball) M η (chi 4) gB)
    (hT : ∀ z ∈ ball a₀ ρ, z ∈ Hbar → (z ∈ T ↔ M z ∈ T')) (hab : M a = b)
    (tip : TipCond M fA fB T T' a₀ b ρ)
    (germ : ∀ δ > 0, ∃ z ∈ ball (0 : ℂ) δ, z ∈ H ∧ (fA z ∈ ball a₀ ρ → M (fA z) ∈ fB '' H))
    {τ₁ τ₂ ρ' e m : ℝ} (hτ₁ : τ₁ ∈ Ico (0 : ℝ) 1) (hτ₂ : τ₂ ∈ Ico (0 : ℝ) 1) (hρ' : ρ' < ρ)
    (hY : ∀ s ∈ Icc 0 τ₁, c₁.run s ≠ pole ∧ ‖fA (value (c₁.run s)) - a₀‖ ≤ ρ')
    (he : e * e = 1) (hm : 0 ≤ m) (hYr : ∀ s ∈ Icc 0 τ₁, ∀ x : ℝ, value (c₁.run s) = x → e * x ∈ Icc 0 m)
    (hr : ∀ x : ℝ, e * x ∈ Icc 0 m → ‖fA x - a₀‖ ≤ ρ' ∧ (x ≠ 0 → fA x ∉ T))
    (hB : ∀ u ∈ Icc 0 τ₂, u ≠ 0 → ∃ s ∈ Icc 0 τ₁, c₂.run u ≠ pole ∧ fB (value (c₂.run u)) = M (fA (value (c₁.run s))) ∧ fA (value (c₁.run s)) ∉ T)
    {ΦA ΦB : SphereMap} (cA : ContinuousOn ΦA (closure half)) (cB : ContinuousOn ΦB (closure half))
    (hΦ : ∀ z ∈ ball a₀ ρ, z ∈ Hbar → ΦA (pt z) = ΦB (pt (M z)))
    {X Y : Curve} (hX : X.Simple) (hYs : Y.Simple) {B₁ B₂ t v : ℝ} {ξ ζ : ℝ → ℝ} (g1 : τ₁ < B₁) (g2 : τ₂ < B₂)
    (d1 : ContinuousOn ξ (Icc 0 B₁)) (n1 : StrictMonoOn ξ (Icc 0 B₁)) (i1 : MapsTo ξ (Icc 0 B₁) (Icc 0 1))
    (d2 : ContinuousOn ζ (Icc 0 B₂)) (n2 : StrictMonoOn ζ (Icc 0 B₂)) (i2 : MapsTo ζ (Icc 0 B₂) (Icc 0 1))
    (r1 : ∀ s ∈ Icc 0 B₁, ΦA (F₁ (c₁.run s)) = X.run (ξ s)) (r2 : ∀ s ∈ Icc 0 B₂, ΦB (F₂ (c₂.run s)) = Y.run (ζ s))
    (e1 : ξ τ₁ = t) (e2 : ζ τ₂ = v) (hXY : X.run t = Y.run v) : Ahead X Y t v := by
  have hA := RA.slit.plate
  have hBp := RB.slit.plate
  have z0 : value (c₁.run 0) = 0 := by rw [show c₁.run 0 = pt 0 from RA.start]; rfl
  have I0 : (0 : ℝ) ∈ Icc 0 τ₁ := ⟨le_rfl, hτ₁.1⟩
  have hsub : ball a₀ ρ ⊇ closedBall a₀ ρ' := closedBall_subset_ball hρ'
  have inB : ∀ {z : ℂ}, ‖z - a₀‖ ≤ ρ' → z ∈ ball a₀ ρ := fun h => hsub (by rwa [mem_closedBall, dist_eq_norm])
  have h0B : fA 0 ∈ ball a₀ ρ := by have := (hY 0 I0).2; rw [z0] at this; exact inB this
  -- the zone
  obtain ⟨δ, hδ, hz⟩ := zn_zero hA h0B
  obtain ⟨z₀, hz1, hz2, hz3⟩ := germ δ hδ
  obtain ⟨hz4, h0U⟩ := hz z₀ hz1 hz2
  set O := connectedComponentIn {w | w ∈ H ∧ fA w ∈ ball a₀ ρ} z₀ with hO
  set U := zn fA a₀ ρ O with hU
  have hOv := zone_over hM RA.slit RB.slit hT hO hz2 hz4 (hz3 hz4)
  have hL := zone_loc (O := O) hM hA
  set P := N59_1Fin.trans (M ∘ fA) fB with hP
  have hP0 : P 0 = 0 := zone_tip hL RA.slit RB.slit hOv h0U hab hT tip
  have hd := loc_trans_diff hL hBp hOv
  have hpos : 0 < deriv P 0 := by
    have := loc_trans_deriv hL hBp hOv (x := 0) (by rwa [Complex.ofReal_zero])
    rwa [Complex.ofReal_zero] at this
  have hμ₀ := loc_trans_lift hL hBp hOv
  obtain ⟨n, hn⟩ := exists_ground (zn_open hA) h0U hd hpos hμ₀
  set μ : ℂ → ℝ := fun z => η (fA z) + θA z - θB (P z) - n * (2 * π) with hμd
  have hμ : Lift (U ∩ H) P μ := by
    refine ⟨hμ₀.1.sub continuousOn_const, fun z hz => ?_⟩
    obtain ⟨h1, h2⟩ := hμ₀.2 z hz
    refine ⟨h1, h2.trans ?_⟩
    congr 1
    unfold cis
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨n, ?_⟩
    simp only [hμd]; push_cast; ring
  have hG : ∀ V : Set ℂ, IsOpen V → (0 : ℂ) ∈ V → ∃ p : ℝ, (p : ℂ) ∈ V ∧ Tendsto μ (𝓝[H] (p : ℂ)) (𝓝 0) := fun V _ h0 =>
    ⟨0, by rwa [Complex.ofReal_zero], by rw [Complex.ofReal_zero]; exact hn⟩
  have hf := zone_field hM hA hBp hOv hg μ
  have hPbar : ∀ z ∈ U, z ∈ Hbar → P z ∈ Hbar := fun z hz h => by
    by_contra hn
    exact absurd h (not_le.2 ((loc_im_sign hL hBp hOv hz).2.2 (not_le.1 hn)))
  have hW := N67_1Fin.opening_cross (by norm_num : (0 : ℝ) < 4) (zn_open hA) h0U hd hP0 (Complex.pos_iff.1 hpos).1
    (fun z hz => loc_trans_conj hL hBp hOv hz) (fun z hz => zn_symm hz) (fun z hz h => trans_mem hOv hz h) (loc_trans_inj hL hBp hOv) hμ hG
    (hC.reads _ RA.mem) (hC.reads _ RB.mem) hf
  -- the set without holes
  have cv : ContinuousOn (fun s => value (c₁.run s)) (Icc 0 τ₁) := fun s hs => by
    have h5 : ContinuousAt value (c₁.run s) := by
      rw [← N17_2Chart.pt_value (hY s hs).1]; exact N59_2Fin.continuousAt_value
    exact (h5.comp (N17_2Window.continuous_run c₁).continuousAt).continuousWithinAt
  set Y₀ : Set ℂ := (fun s => value (c₁.run s)) '' Icc 0 τ₁ with hY₀
  have hv : ∀ s ∈ Icc 0 τ₁, value (c₁.run s) ∈ Hbar ∧ pt (value (c₁.run s)) = c₁.run s := fun s hs =>
    val_mem RA.sub hs.1 (hs.2.trans hτ₁.2.le) (hY s hs).1
  obtain ⟨K, k1, k2, k3, k4, k5, k6, k7, k8⟩ := exists_fill hA.cont hA.hol (isCompact_Icc.image_of_continuousOn cv)
    (isPreconnected_Icc.image _ cv) (Y := Y₀) ⟨0, I0, z0⟩ (by rintro _ ⟨s, hs, rfl⟩; exact (hv s hs).1) he hm
    (by rintro x ⟨s, hs, h⟩; exact hYr s hs x h) (a := a₀) (ρ := ρ') (by rintro _ ⟨s, hs, rfl⟩; exact (hY s hs).2) fun x hx => (hr x hx).1
  have hKU : K ⊆ U := zn_sub hA hO k2 (fun z hz => inB (k7 z hz)) ⟨0, k3, h0U⟩
  have realK : ∀ {z : ℂ}, z ∈ K → (P z).im = 0 → z = z.re := fun {z} hz h => by
    obtain ⟨i1, i2⟩ := loc_im_sign hL hBp hOv (hKU hz)
    refine Complex.ext (by simp) ?_
    rcases lt_trichotomy z.im 0 with h4 | h4 | h4
    · exact absurd (i2.1 h4) (by change ¬ (P z).im < 0; rw [h]; exact lt_irrefl _)
    · simpa using h4
    · exact absurd (i1.1 h4) (by change ¬ 0 < (P z).im; rw [h]; exact lt_irrefl _)
  have hm₁ : ∀ y ∈ w₁.marks, (y : ℂ) ∈ K → y = 0 := fun y hy hyK => by
    by_contra h
    exact (hr y (k8 y hyK)).2 h (RA.marks y hy h)
  have hm₂ : ∀ y ∈ w₂.marks, (y : ℂ) ∈ P '' K → y = 0 := by
    rintro y hy ⟨z, hz, h⟩
    by_contra h0
    have h1 := realK hz (by rw [h]; simp)
    set x := z.re
    rw [h1] at hz h
    have h2 := loc_trans_eq hL hBp hOv (hKU hz) (real_mem x)
    change fB (P x) = M (fA x) at h2
    rw [h] at h2
    have h3 : fA x ∈ T := (hT _ (zn_ball (hKU hz) (real_mem x)) (hA.maps (real_mem x))).2 (h2 ▸ RB.marks y hy h0)
    have h4 : x = 0 := by by_contra hx; exact (hr x (k8 x hz)).2 hx h3
    rw [h4, Complex.ofReal_zero, hP0] at h
    exact h0 (Complex.ofReal_eq_zero.1 h.symm)
  have ret₁ : (c₁.part 0 τ₁).trace ⊆ pt '' K := by
    rw [N47_3Fin.trace_part c₁ le_rfl hτ₁.1 hτ₁.2.le]
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨_, k6 (mem_image_of_mem _ hs), (hv s hs).2⟩
  have ret₂ : (c₂.part 0 τ₂).trace ⊆ pt '' (P '' K) := by
    rw [N47_3Fin.trace_part c₂ le_rfl hτ₂.1 hτ₂.2.le]
    rintro _ ⟨u, hu, rfl⟩
    by_cases hu0 : u = 0
    · rw [hu0]; exact ⟨0, ⟨0, k3, hP0⟩, RB.start.symm⟩
    obtain ⟨s, hs, h1, h2, h3⟩ := hB u hu hu0
    have hzK : value (c₁.run s) ∈ K := k6 (mem_image_of_mem _ hs)
    have hzH := (hv s hs).1
    obtain ⟨h4, h5⟩ := val_mem RB.sub hu.1 (hu.2.trans hτ₂.2.le) h1
    have h6 := loc_trans_eq hL hBp hOv (hKU hzK) hzH
    change fB (P (value (c₁.run s))) = M (fA (value (c₁.run s))) at h6
    have h7 : value (c₂.run u) = P (value (c₁.run s)) := RB.slit.single h4 (hPbar _ (hKU hzK) hzH) (h2.trans h6.symm) (by
      rw [h2]; exact fun h => h3 ((hT _ (zn_ball (hKU hzK) hzH) (hA.maps hzH)).2 h))
    exact ⟨_, ⟨_, hzK, h7.symm⟩, h5⟩
  obtain ⟨i, A, B, hAv, hBv, hSeg, hAm, hBm, hPp, hv₁, hv₂⟩ := N62_4.buffered_common_launch (k := 4) (K := K) (U := U) k1 k2 k3 k4 k5
    (zn_open hA) hKU (P := P) hd (loc_trans_inj hL hBp hOv) hP0 hpos (fun z hz => loc_trans_conj hL hBp hOv hz)
    (fun z hz => trans_mem hOv hz.1 hz.2) hμ (hC.ready _ RA.mem) (hC.ready _ RB.mem) hm₁ hm₂
    (fun V hV h0V => by
      obtain ⟨w, hw, h1⟩ := hG V hV h0V
      exact ⟨w, hw, h1.mono_left (nhdsWithin_mono _ inter_subset_right)⟩) hf RA.start RB.start RA.sub RB.sub hW
    (hC.test _ RA.mem) (hC.test _ RB.mem) hC.code hτ₁ hτ₂ ret₁ ret₂
  set L := closure (onSphere (diskRadiiNest i).outer.inside) with hLd
  have mA : MapsTo F₁ (A.embed '' L) (closure half) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨v, hv, h1, -⟩ := hPp z hz
    rw [h1, RA.eq v hv.2]; exact mem_shut (hA.maps hv.2)
  have mB : MapsTo F₂ (B.embed '' L) (closure half) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨v, hv, -, h1⟩ := hPp z hz
    rw [h1, RB.eq _ (hPbar v hv.1 hv.2)]; exact mem_shut (hBp.maps (hPbar v hv.1 hv.2))
  refine N72_8Fin.launch_ahead (N62_4.diskRadiiNest_valid i) hAv hBv RA.start RB.start RA.sub RB.sub hSeg hτ₁.1 hτ₂.1 hτ₁.2 hτ₂.2 hv₁ hv₂
    (F := ΦA ∘ F₁) (G := ΦB ∘ F₂) (cA.comp (RA.cont.mono (image_subset_iff.2 hAm)) mA) (cB.comp (RB.cont.mono (image_subset_iff.2 hBm)) mB)
    (fun z hz => ?_) hX hYs g1 g2 d1 n1 i1 d2 n2 i2 r1 r2 e1 e2 hXY
  obtain ⟨v, hv, h1, h2⟩ := hPp z hz
  show ΦA (F₁ (A.embed z)) = ΦB (F₂ (B.embed z))
  have h3 := loc_trans_eq hL hBp hOv hv.1 hv.2
  change fB (P v) = M (fA v) at h3
  rw [h1, h2, RA.eq v hv.2, RB.eq _ (hPbar v hv.1 hv.2), h3]
  exact hΦ _ (zn_ball hv.1 hv.2) (hA.maps hv.2)

end CriticalFK.P226
