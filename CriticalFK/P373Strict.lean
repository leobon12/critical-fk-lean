import CriticalFK.P373Limit
import CriticalFK.P373Cut

/-! P373: a complete step of a shell without shortcuts contains a portion with the strict
charge. Marked portions of bad walks converge to a certificate in a permitted rectangle. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P373
open CriticalFK.S17

theorem tendsto_of_loss {f : ℕ → ℝ} {m : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, |f n - m| ≤ ε) : Tendsto f atTop (𝓝 m) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h (ε / 2) (half_pos hε)] with n hn
  rw [Real.dist_eq]; linarith

/-- The rectangles centered on the middle circle are permitted. -/
theorem permitted {O : Window} {g : S15.ShellGeometry} {s : S15.Shell} (hg : g.Valid)
    (hr : 0 < s.radius)
    (hO : Metric.closedBall s.center (g.enlargement * s.radius) ⊆ (O : Set ℂ)) {d δ : ℝ}
    (hd : 0 < d) (hδ : 0 < δ) (hdδ : d + δ < (g.outer - g.inner) / 100) {z : O} {e : Fin 4}
    (hz : dist z.1 s.center = mid g s) :
    PermittedRectangle (O := O) (middle g s) (buffer g s) (d * s.radius) (δ * s.radius)
      ⟨z.1, d * s.radius, e⟩ := by
  obtain ⟨hc, hci, hio, hoe, -⟩ := hg
  refine ⟨rfl, mul_pos hd hr, mul_pos hδ hr, ⟨z, ⟨hz.ge, ?_⟩, rfl⟩, ?_⟩
  · rw [hz]; exact mul_le_mul_of_nonneg_right (by linarith) hr.le
  · intro p hp q hq
    have h1 : dist p z.1 ≤ 2 * (d * s.radius) := carrier_dist hp
    have h2 : dist q p ≤ δ * s.radius := hq
    have h3 := dist_triangle q p z.1
    have h4 := dist_triangle q z.1 s.center
    have h5 := dist_triangle_left z.1 s.center q
    have h6 : (d + δ) * s.radius < (g.outer - g.inner) / 100 * s.radius :=
      mul_lt_mul_of_pos_right hdδ hr
    have h7 : 0 < g.clearance * s.radius := mul_pos hc hr
    have h8 : g.outer * s.radius < g.enlargement * s.radius := mul_lt_mul_of_pos_right hoe hr
    have h9 : g.inner * s.radius < g.outer * s.radius := mul_lt_mul_of_pos_right hio hr
    have h10 : 0 < δ * s.radius := mul_pos hδ hr
    have h11 : 0 < d * s.radius := mul_pos hd hr
    unfold mid at hz
    have h12 : dist q s.center < g.enlargement * s.radius := by nlinarith
    exact ⟨⟨q, hO h12.le⟩, ⟨by change _ < dist q s.center; nlinarith, h12⟩, rfl⟩

variable {Ω : Type} {O : Window} {W : ℕ → Type} {E : PassageData Ω O W} {ω : Ω}
  {D : P02.Distance O} {g : S15.ShellGeometry} {K : Set O}
  {u : ℕ → ℕ} {w : (j : ℕ) → W (u j)} {x y : O} {B : ℝ≥0}

theorem strict_step (hE : OrderedWalkLaws E) (hpu : E.PositiveUnits)
    (hmesh : VanishingEdgeMesh E ω) (hA : ClosedAttainability E ω) (hg : g.Valid)
    {s : S15.Shell} (hr : 0 < s.radius)
    (hO : Metric.closedBall s.center (g.enlargement * s.radius) ⊆ (O : Set ℂ))
    {d δ a ξ δ₁ : ℝ} {c c₂ c₁ : ℝ≥0} (hd : 0 < d) (hδ : 0 < δ)
    (hdδ : d + δ < (g.outer - g.inner) / 100) (hcc : c < c₂) (hcc' : c₂ < c₁)
    (hδ₁0 : 0 < δ₁) (hδ₁ : δ₁ < ((c₂ : ℝ) - c) * a) (hF : FaceCharge D g s d δ a ξ)
    (hN : ¬ RectangleShortcut E ω D (middle g s) (buffer g s) (d * s.radius) (δ * s.radius) c₁)
    (hP : Protected E ω u w K x y) (hB : ∀ᶠ j in atTop, E.cost ω (u j) (w j) ≤ B) :
    ∀ᶠ n in atTop, ∀ p q, p ≤ q → q ≤ E.edges ω (u n) (w n) →
      dist (E.vertex ω (u n) (w n) p).1 s.center ≤ g.inner * s.radius →
      g.outer * s.radius ≤ dist (E.vertex ω (u n) (w n) q).1 s.center →
      ∃ a' b', p ≤ a' ∧ a' ≤ b' ∧ b' ≤ q ∧
        ENNReal.ofReal (δ₁ * S18.weight ξ s.label) + (c : ℝ≥0∞) *
          D (E.vertex ω (u n) (w n) a', E.vertex ω (u n) (w n) b') ≤
            E.cost ω (u n) (E.part (u n) (w n) a' b') ∧
        ENNReal.ofReal ((c₂ : ℝ) * a * S18.weight ξ s.label) ≤
          E.cost ω (u n) (E.part (u n) (w n) a' b') := by
  obtain ⟨hc, hci, hio, hoe, -⟩ := id hg
  have hdr : 0 < d * s.radius := mul_pos hd hr
  have hδr : 0 < δ * s.radius := mul_pos hδ hr
  have hdδr : (d + δ) * s.radius < (g.outer - g.inner) / 100 * s.radius :=
    mul_lt_mul_of_pos_right hdδ hr
  have hior : g.inner * s.radius < g.outer * s.radius := mul_lt_mul_of_pos_right hio hr
  by_contra hcon
  obtain ⟨hu, hK, -, -, hav, -, -, hV⟩ := hP
  obtain ⟨C, hC, hKC⟩ := compact_nbhd hK
  obtain ⟨φ, hφ, h⟩ := extraction_of_frequently_atTop ((not_eventually.1 hcon).and_eventually
    (hB.and ((hV _ isOpen_interior hKC).and (hu.tendsto_atTop.eventually (hmesh _ hdr)))))
  simp only [not_forall] at h
  choose hbad hcost hrC hm₀ using h
  choose p q hpq hq hin hout hbad using hbad
  choose i A' B' e hi h1 h2 h3 hcut using fun n => discrete_cut hE (hav (φ n)) (c := s.center)
    (m := mid g s) hdr (hm₀ n) (hpq n) (hq n) hdr.le (by have := hin n; unfold mid; nlinarith)
    (by have := hout n; unfold mid; nlinarith)
  have L := fun n => (hE.1 ω _ _ (hav (φ n))).2.2.1 (A' n) (B' n) (h2 n) ((h3 n).trans (hq n))
  have hs : ∀ n, range (E.draw ω (u (φ n)) (E.part (u (φ n)) (w (φ n)) (A' n) (B' n))) ⊆
    range (E.draw ω (u (φ n)) (w (φ n))) := fun n => (L n).2.2.2.2
  let Z : ℕ → O := fun n => E.vertex ω (u (φ n)) (w (φ n)) (i n)
  let X : ℕ → O := fun n => E.vertex ω (u (φ n)) (w (φ n)) (A' n)
  let Y : ℕ → O := fun n => E.vertex ω (u (φ n)) (w (φ n)) (B' n)
  have hXr : ∀ n, X n ∈ range (E.draw ω (u (φ n)) (E.part (u (φ n)) (w (φ n)) (A' n) (B' n))) :=
    fun n => ⟨0, (L n).2.2.1⟩
  have hYr : ∀ n, Y n ∈ range (E.draw ω (u (φ n)) (E.part (u (φ n)) (w (φ n)) (A' n) (B' n))) :=
    fun n => ⟨1, (L n).2.2.2.1⟩
  have hZr : ∀ n, Z n ∈ range (E.draw ω (u (φ n)) (w (φ n))) := fun n => by
    have := (hE.1 ω _ _ (hav (φ n))).2.2.1 (i n) (i n) le_rfl (hi n)
    exact this.2.2.2.2 ⟨0, this.2.2.1⟩
  obtain ⟨⟨e₀, z, x', y'⟩, -, ψ, hψ, hlim⟩ :=
    ((isCompact_univ (X := Fin 4)).prod (hC.prod (hC.prod hC))).tendsto_subseq
      (x := fun n => (e n, Z n, X n, Y n)) fun n => ⟨mem_univ _, interior_subset (hrC n (hZr n)),
        interior_subset (hrC n (hs n (hXr n))), interior_subset (hrC n (hs n (hYr n)))⟩
  have hφψ := hφ.comp hψ
  rw [Prod.tendsto_iff, Prod.tendsto_iff, Prod.tendsto_iff] at hlim
  obtain ⟨he, hz, hx, hy⟩ := hlim
  have he : ∀ᶠ n in atTop, e (ψ n) = e₀ := 
    he.eventually ((isOpen_discrete {e₀}).mem_nhds rfl)
  have hz : Tendsto (fun n => (Z (ψ n)).1) atTop (𝓝 z.1) := (continuous_subtype_val.tendsto _).comp hz
  have hx' : Tendsto (fun n => (X (ψ n)).1) atTop (𝓝 x'.1) :=
    (continuous_subtype_val.tendsto _).comp hx
  have hy' : Tendsto (fun n => (Y (ψ n)).1) atTop (𝓝 y'.1) :=
    (continuous_subtype_val.tendsto _).comp hy
  -- the losses vanish
  have hloss : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      CutAt E ω (u (φ (ψ n))) (w (φ (ψ n))) s.center (mid g s) (d * s.radius) (i (ψ n)) (A' (ψ n))
        (B' (ψ n)) e₀ ε := by
    intro ε hε
    filter_upwards [he, (hu.comp hφψ).tendsto_atTop.eventually (hmesh ε hε)] with n h1 h2
    exact h1 ▸ hcut (ψ n) ε h2
  have hal : ∀ {f : ℕ → ℂ} {l : ℂ}, Tendsto f atTop (𝓝 l) →
      Tendsto (fun n => al e₀ (f n - (Z (ψ n)).1)) atTop (𝓝 (al e₀ (l - z.1))) := fun hf =>
    ((continuous_al e₀).tendsto _).comp (hf.sub hz)
  have hac : ∀ {f : ℕ → ℂ} {l : ℂ}, Tendsto f atTop (𝓝 l) →
      Tendsto (fun n => |ac e₀ (f n - (Z (ψ n)).1)|) atTop (𝓝 |ac e₀ (l - z.1)|) := fun hf =>
    (((continuous_ac e₀).tendsto _).comp (hf.sub hz)).abs
  have hzmid : dist z.1 s.center = mid g s := tendsto_nhds_unique
    (hz.dist tendsto_const_nhds) (tendsto_of_loss fun ε hε => (hloss ε hε).mono fun n h => h.1)
  let R : HalfRectangle := ⟨z.1, d * s.radius, e₀⟩
  have hR : PermittedRectangle (O := O) (middle g s) (buffer g s) (d * s.radius) (δ * s.radius) R :=
    permitted hg hr hO hd hδ hdδ hzmid
  -- limits of points of the marked portions lie in the rectangle
  have hin' : ∀ (f : ℕ → O) (l : O) (χ : ℕ → ℕ), StrictMono χ →
      (∀ n, f n ∈ range (E.draw ω (u (φ (ψ (χ n)))) (E.part (u (φ (ψ (χ n)))) (w (φ (ψ (χ n))))
        (A' (ψ (χ n))) (B' (ψ (χ n)))))) → Tendsto f atTop (𝓝 l) → l.1 ∈ R.carrier := by
    intro f l χ hχ hf hl
    have hl' : Tendsto (fun n => (f n).1 - (Z (ψ (χ n))).1) atTop (𝓝 (l.1 - z.1)) :=
      ((continuous_subtype_val.tendsto _).comp hl).sub (hz.comp hχ.tendsto_atTop)
    have h1 := ((continuous_al e₀).tendsto _).comp hl'
    have h2 := (((continuous_ac e₀).tendsto _).comp hl').abs
    have hev := fun ε hε => hχ.tendsto_atTop.eventually (hloss ε hε)
    refine ⟨?_, le_of_eventually_loss h1 fun ε hε => (hev ε hε).mono fun n h =>
      (h.2.2.2 _ (hf n)).2.1, le_of_eventually_loss h2 fun ε hε => (hev ε hε).mono fun n h =>
      (h.2.2.2 _ (hf n)).2.2⟩
    have := le_of_eventually_loss (d := 0) h1.neg fun ε hε => (hev ε hε).mono fun n h => by
      have := (h.2.2.2 _ (hf n)).1
      change -al e₀ ((f n).1 - (Z (ψ (χ n))).1) ≤ 0 + ε
      change -ε ≤ al e₀ ((f n).1 - (Z (ψ (χ n))).1) at this
      linarith
    change 0 ≤ al e₀ (l.1 - z.1)
    linarith
  have hx'R := hin' _ x' id strictMono_id (fun n => hXr (ψ n)) hx
  have hy'R := hin' _ y' id strictMono_id (fun n => hYr (ψ n)) hy
  have hx'f : x'.1 ∈ R.face false := by
    refine mem_face.2 ⟨hx'R, ?_⟩
    rw [ite_eq_right (by simp)]
    exact tendsto_nhds_unique (hal hx') (tendsto_of_loss fun ε hε => (hloss ε hε).mono
      fun n h => by rw [sub_zero]; exact h.2.1)
  have hy'f : y'.1 ∈ R.face true := by
    refine mem_face.2 ⟨hy'R, ?_⟩
    rw [ite_eq_left rfl]
    exact tendsto_nhds_unique (hal hy') (tendsto_of_loss fun ε hε => (hloss ε hε).mono
      fun n h => h.2.2.1)
  have hRO : R.carrier ⊆ range (Subtype.val : O → ℂ) := fun p hp =>
    image_subset_range _ _ (hR.2.2.2.2 p hp (Metric.mem_closedBall_self hδr.le))
  have hK₀ : IsCompact (Subtype.val ⁻¹' R.carrier : Set O) :=
    (Topology.IsInducing.subtypeVal.isCompact_preimage_iff hRO).2 (isCompact_carrier R)
  let v : (n : ℕ) → W (u (φ (ψ n))) := fun n =>
    E.part (u (φ (ψ n))) (w (φ (ψ n))) (A' (ψ n)) (B' (ψ n))
  have hrange : ∀ V : Set O, IsOpen V → Subtype.val ⁻¹' R.carrier ⊆ V →
      ∀ᶠ n in atTop, range (E.draw ω (u (φ (ψ n))) (v n)) ⊆ V := by
    intro V hV hRV
    by_contra hcon
    obtain ⟨χ, hχ, h⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
    choose f hf hfV using fun n => not_subset.1 (h n)
    obtain ⟨l, -, θ, hθ, hl⟩ := hC.tendsto_subseq fun n =>
      interior_subset (hrC _ (hs _ (hf n)))
    have := hin' _ l (χ ∘ θ) (hχ.comp hθ) (fun n => hf (θ n)) hl
    obtain ⟨n, hn⟩ := (hl.eventually (hV.mem_nhds (hRV this))).exists
    exact hfV _ hn
  have hprot : Protected E ω (fun n => u (φ (ψ n))) v (Subtype.val ⁻¹' R.carrier) x' y' :=
    ⟨hu.comp hφψ, hK₀, hx'R, hy'R, fun n => (L _).1, hx.congr fun n => (L _).2.2.1.symm,
      hy.congr fun n => (L _).2.2.2.1.symm, hrange⟩
  have hcv : ∀ n, E.cost ω (u (φ (ψ n))) (v n) ≤ B := fun n =>
    (part_cost_le hE hpu (hav _) (h2 _) ((h3 _).trans (hq _))).trans (hcost _)
  set Λ := liminf (fun n => E.cost ω (u (φ (ψ n))) (v n)) atTop with hΛ
  have hΛt : Λ ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top
    (liminf_le_of_frequently_le' (Eventually.of_forall hcv).frequently)
  have hcert := certificate_of_protected hE.1 hA hprot (t := Λ.toNNReal)
    (by rw [ENNReal.coe_toNNReal hΛt])
  have hgap : (c₁ : ℝ≥0∞) * P02.internalDistance D (buffer g s) x' y' < Λ := by
    by_contra h
    exact hN ⟨R, x', y', Λ.toNNReal, hR, hx'f, hy'f, hcert, by
      rw [ENNReal.coe_toNNReal hΛt]; exact not_lt.1 h⟩
  have hgap' : (c₁ : ℝ≥0∞) * D (x', y') < Λ :=
    (mul_le_mul' le_rfl (P366.dist_le_internal D _ x' y')).trans_lt hgap
  have hc₁0 : (c₁ : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (zero_le.trans_lt hcc').ne'
  have hDt : D (x', y') ≠ ∞ := fun h => by
    rw [h, ENNReal.mul_top hc₁0] at hgap'; exact not_top_lt hgap'
  have hface := hF R hR x' y' hx'f hy'f
  have hw0 : 0 < S18.weight ξ s.label := P366.weight_pos' ξ _
  obtain ⟨X₀, hX₀⟩ : ∃ X₀, X₀ = (D (x', y')).toReal := ⟨_, rfl⟩
  have hX₀0 : 0 ≤ X₀ := hX₀ ▸ ENNReal.toReal_nonneg
  have hDX : D (x', y') = ENNReal.ofReal X₀ := by rw [hX₀, ENNReal.ofReal_toReal hDt]
  rw [hDX, ENNReal.ofReal_le_ofReal_iff hX₀0] at hface
  have hmulc : ∀ c' : ℝ≥0, (c' : ℝ≥0∞) * ENNReal.ofReal X₀ = ENNReal.ofReal (c' * X₀) := fun c' => by
    rw [ENNReal.ofReal_mul c'.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  rw [hDX, hmulc] at hgap'
  have hccr : (c : ℝ) < c₂ := hcc
  have hccr' : (c₂ : ℝ) < c₁ := hcc'
  have k2 : (c₂ : ℝ) * a * S18.weight ξ s.label ≤ c₁ * X₀ := by
    have h1 := mul_le_mul_of_nonneg_left hface c₂.coe_nonneg
    have h2 := mul_le_mul_of_nonneg_right hccr'.le hX₀0
    linarith
  have k1 : δ₁ * S18.weight ξ s.label + c * X₀ ≤ c₁ * X₀ := by
    have h1 := mul_le_mul_of_nonneg_left hface (sub_pos.2 hccr).le
    have h2 := mul_le_mul_of_nonneg_right hccr'.le hX₀0
    have h3 := mul_le_mul_of_nonneg_right hδ₁.le hw0.le
    linarith
  have hlimD : Tendsto (fun n => ENNReal.ofReal (δ₁ * S18.weight ξ s.label) +
      (c : ℝ≥0∞) * D (X (ψ n), Y (ψ n))) atTop
      (𝓝 (ENNReal.ofReal (δ₁ * S18.weight ξ s.label) + (c : ℝ≥0∞) * D (x', y'))) :=
    tendsto_const_nhds.add (ENNReal.Tendsto.const_mul
      ((D.continuous.tendsto _).comp (hx.prodMk_nhds hy)) (Or.inr ENNReal.coe_ne_top))
  have hsum : ENNReal.ofReal (δ₁ * S18.weight ξ s.label) + (c : ℝ≥0∞) * D (x', y') < Λ := by
    rw [hDX, hmulc, ← ENNReal.ofReal_add (mul_pos hδ₁0 hw0).le (mul_nonneg c.coe_nonneg hX₀0)]
    exact (ENNReal.ofReal_le_ofReal k1).trans_lt hgap'
  obtain ⟨m, hm1, hm2⟩ := exists_between hsum
  obtain ⟨n, n1, n2, n3⟩ := ((hlimD.eventually_lt_const hm1).and
    ((eventually_lt_of_lt_liminf (hΛ ▸ hm2)).and (eventually_lt_of_lt_liminf
      (hΛ ▸ (ENNReal.ofReal_le_ofReal k2).trans_lt hgap')))).exists
  exact hbad (ψ n) ⟨A' (ψ n), B' (ψ n), h1 _, h2 _, h3 _, (n1.trans n2).le, n3.le⟩

end CriticalFK.P373
