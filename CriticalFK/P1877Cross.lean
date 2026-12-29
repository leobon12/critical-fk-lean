import CriticalFK.P1877Select

/-! P1877: from the two claims about one recipe to `P567.Crosses`. The competitor (`new_path`) is cheap, so `Passage` applies, and the
passage from tube to tube through the chamber costs almost the distance of the shortcut (`crosses`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1877
open I01 P567 H20

theorem shift_support {a : Scene} {r : Room} {x t : Fin 2 → ℂ} {d δ₀ ε b T : ℝ} {q : Gates} {I : Finset (Fin q.n)}
    (h : a.Good r x t d δ₀ ε q I b T) (J : ℝ) : tsupport (a.recipe J).shift ⊆ {w | 1 < ‖w‖ ∧ ‖w‖ < 2} := by
  refine Subset.trans (closure_minimal (fun w hw => ?_) ((isClosed_tsupport a.g).union (isClosed_tsupport a.χ)))
    (union_subset h.supp_g h.supp_χ)
  by_contra hn
  have h1 : w ∉ tsupport a.g := fun h => hn (Or.inl h)
  have h2 : w ∉ tsupport a.χ := fun h => hn (Or.inr h)
  exact hw (by simp [Scene.recipe, S18.Recipe.shift, image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2])

theorem recipe_ok {a : Scene} {r : Room} {x t : Fin 2 → ℂ} {d δ₀ ε b T : ℝ} {q : Gates} {I : Finset (Fin q.n)}
    (h : a.Good r x t d δ₀ ε q I b T) (J : ℝ) :
    RecipeOK (a.recipe J) ∧ S16.ConstantNear (closure r.V) (a.recipe J).shift b := by
  have hs := shift_support h J
  refine ⟨⟨h.smooth_g, h.smooth_χ, h.compact_g, h.compact_χ, disjoint_left.2 fun w hw hw' => ?_, fun w hw => ?_⟩, ?_⟩
  · have h1 := (hs hw).1
    have h2 : ‖w‖ ≤ 3/4 := by
      have : ‖w‖ ≤ shellGeometry.inner - shellGeometry.clearance := by simpa using hw'
      norm_num [shellGeometry] at this; exact this
    linarith
  · simpa using (hs hw).2
  · obtain ⟨W, h1, h2, h3⟩ := h.plateau
    exact ⟨W, h1, h2, fun w hw => by simp [Scene.recipe, S18.Recipe.shift, (h3 w hw).1, (h3 w hw).2]⟩

theorem shift_continuous {a : Scene} {r : Room} {x t : Fin 2 → ℂ} {d δ₀ ε b T : ℝ} {q : Gates} {I : Finset (Fin q.n)}
    (h : a.Good r x t d δ₀ ε q I b T) (J : ℝ) (s : S15.Shell) : Continuous ((a.recipe J).placed s) :=
  ((h.smooth_g.continuous.sub (continuous_const.mul h.smooth_χ.continuous))).comp (by fun_prop :
    Continuous fun z : ℂ => (z - s.center) / (s.radius : ℂ))

variable {lo hi : ℕ → ℝ} {s : S15.Shell} {w : ℝ} {m m' : P02.Distance Chart} {V : Set Chart} {ξ : ℝ}

/-- Where f ≤ M, the new cost is at most e^(ξM) times the old one. -/
theorem internal_le_weight {f : ℂ → ℝ} (hξ : 0 ≤ ξ) (hf : Continuous f) (hm : P02.IsLocalLengthMetric m)
    (h : P569.Weighted ξ f m m') {A : Set Chart} {M : ℝ} (hM : ∀ z ∈ A, f z.1 ≤ M) (y z : Chart) :
    P02.internalDistance m' A y z ≤ ENNReal.ofReal (Real.exp (ξ * M)) * P02.internalDistance m A y z := by
  have hpos : ENNReal.ofReal (Real.exp (ξ * M)) ≠ 0 := by simp [Real.exp_pos]
  conv_rhs => unfold P02.internalDistance
  simp only [ENNReal.mul_iInf_of_ne hpos ENNReal.ofReal_ne_top]
  refine le_iInf fun p => le_iInf fun h0 => le_iInf fun h1 => le_iInf fun hA => ?_
  rw [← h0, ← h1]
  exact (internal_le p hA).trans (P569.weighted_length_le hξ hf hm h fun t => hM _ (hA t))

theorem room_ball {r : Room} (hr : r.Good) : r.Bd ⊆ {v | 5/4 < ‖v‖ ∧ ‖v‖ < 7/4} := by
  obtain ⟨z, ρ, -, h1, h2⟩ := hr.inside
  exact h1.trans (Metric.ball_subset_closedBall.trans h2)

/-- What a shortcut from p 0 to p 1 gives, in the old metric. -/
structure Fit (r : Room) (s : S15.Shell) (w : ℝ) (m : P02.Distance Chart) (lo' e cor β : ℝ) (p : Fin 2 → Chart) : Prop where
  tips : Tips r s w m (e * β) p
  corridor : P02.internalDistance m (coord s ⁻¹' r.V) (p 0) (p 1) ≤ ENNReal.ofReal (cor * β * w)
  large : ENNReal.ofReal (lo' * β * w) ≤ P02.internalDistance m (coord s ⁻¹' r.Bd) (p 0) (p 1)

/-- Anchors with near-optimal arrivals, and the price of the old visit. -/
structure Anchors (lo : ℕ → ℝ) (x : Fin 2 → ℂ) (s : S15.Shell) (w : ℝ) (m : P02.Distance Chart) (V : Set Chart) (d τ : ℝ)
    (P : Fin 2 → Chart) : Prop where
  open_V : IsOpen V
  disk : coord s ⁻¹' Metric.ball 0 4 ⊆ V
  out : ∀ j, 4 ≤ ‖coord s (P j)‖
  hits : ∀ j, Hit s m V (P j) (x j) d (τ * w)
  finite : ∀ j, entry s m V (P j) ≠ ∞
  bounded : P02.internalDistance m V (P 0) (P 1) ≠ ∞
  old : entry s m V (P 0) + entry s m V (P 1) + ENNReal.ofReal (2 * lo 0 * w) ≤ P02.internalDistance m V (P 0) (P 1)

/-- The two conclusions of `Cheap`. -/
structure Joined (a : Scene) (x : Fin 2 → ℂ) (s : S15.Shell) (w : ℝ) (m' : P02.Distance Chart) (d κ : ℝ) (p : Fin 2 → Chart) : Prop where
  tube : ∀ j z, coord s z ∈ a.N j → P02.internalDistance m' (coord s ⁻¹' Metric.ball 0 4) z (p j) ≤ ENNReal.ofReal (7/4 * κ * w)
  cap : ∀ j y, ‖coord s y‖ = 2 → dist (coord s y) (x j) ≤ d → ∃ z, coord s z ∈ a.N j ∧
    P02.internalDistance m' (coord s ⁻¹' Metric.ball 0 4) y z ≤ ENNReal.ofReal (κ * w)

variable {a : Scene} {r : Room} {x t : Fin 2 → ℂ} {d δ₀ ε b T : ℝ} {q : Gates} {I : Finset (Fin q.n)}

/-- The competitor (E9.8): two arrivals, two caps, two tubes, the corridor in V. -/
theorem new_path (ha : a.Good r x t d δ₀ ε q I b T) (hr : r.Good) (hξ : 0 ≤ ξ) (hw : 0 < w) (hm : P02.IsLocalLengthMetric m) {J : ℝ}
    (hW : P569.Weighted ξ ((a.recipe J).placed s) m m') {e cor lam lo' : ℝ} (he : 0 < e) (hc : 0 < cor) (hl : 0 < lam)
    {P p : Fin 2 → Chart} (hP : Anchors lo x s w m V d (e * lam) P) (hj : Joined a x s w m' d (e * lam) p)
    (hF : Fit r s w m lo' e cor (lam * Real.exp (-(ξ * b))) p) :
    P02.internalDistance m' V (P 0) (P 1) ≤
      entry s m V (P 0) + entry s m V (P 1) + ENNReal.ofReal ((cor + 8 * e) * lam * w) := by
  have hf := shift_continuous ha J s
  have hm' := weighted_metric hf hm hW
  have arrive (j : Fin 2) : P02.internalDistance m' V (P j) (p j) ≤ entry s m V (P j) + ENNReal.ofReal (15/4 * (e * lam) * w) := by
    obtain ⟨η, h0, h1, h2, h3, h4, h5⟩ := hP.hits j
    obtain ⟨z, hz, hz'⟩ := hj.cap j _ h1 h2
    have a1 : P02.internalDistance m' V (P j) (η 1) ≤ entry s m V (P j) + ENNReal.ofReal (e * lam * w) := by
      have h := internal_le (d := m') η h3
      rw [h0] at h
      refine h.trans (le_trans ?_ h5)
      have h6 := P569.weighted_length_le (M := 0) hξ hf hm hW (p := η) fun t => by
        have hn : 2 ≤ ‖coord s (η t)‖ := by
          rcases (unitInterval.le_one' (t := t)).eq_or_lt with e1 | e1
          · rw [e1, h1]
          · exact (h4 t e1).le
        have : (a.recipe J).shift (coord s (η t)) = 0 := image_eq_zero_of_notMem_tsupport fun hc => by
          have := (shift_support ha J hc).2
          linarith
        exact this.le
      simpa using h6
    refine (P46.internalDistance_triangle m' hm' V _ (η 1) _).trans ((add_le_add a1
      ((P46.internalDistance_triangle m' hm' V _ z _).trans (add_le_add ((internal_mono hP.disk _ _).trans hz')
        ((internal_mono hP.disk _ _).trans (hj.tube j z hz))))).trans (le_of_eq ?_))
    rw [show 15/4 * (e * lam) * w = e * lam * w + (e * lam * w + 7/4 * (e * lam) * w) by ring,
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
    ring
  have mid : P02.internalDistance m' V (p 0) (p 1) ≤ ENNReal.ofReal (cor * lam * w) := by
    have hsub : coord s ⁻¹' r.V ⊆ V := (preimage_mono fun v hv => by
      have := room_ball hr (hr.sub (subset_closure hv))
      rw [mem_ball_zero_iff]; linarith [this.2]).trans hP.disk
    obtain ⟨W, -, g2, g3⟩ := ha.plateau
    refine (internal_mono hsub _ _).trans ((internal_le_weight (M := b) hξ hf hm hW (fun z hz => ?_) _ _).trans ?_)
    · have := g3 _ (g2 (subset_closure hz))
      change a.g (coord s z) - J * a.χ (coord s z) ≤ b
      rw [this.1, this.2]; simp
    · refine (mul_le_mul_right hF.corridor _).trans ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      have : Real.exp (ξ * b) * Real.exp (-(ξ * b)) = 1 := by rw [← Real.exp_add]; simp
      linear_combination (cor * lam * w) * this
  refine (P46.internalDistance_triangle m' hm' V _ (p 0) _).trans ((add_le_add (arrive 0)
    ((P46.internalDistance_triangle m' hm' V _ (p 1) _).trans (add_le_add mid
      ((internal_symm hm' V _ _).le.trans (arrive 1))))).trans ?_)
  have e1 : ENNReal.ofReal (15/4 * (e * lam) * w) + (ENNReal.ofReal (cor * lam * w) + ENNReal.ofReal (15/4 * (e * lam) * w)) ≤
      ENNReal.ofReal ((cor + 8 * e) * lam * w) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 < e * lam * w := by positivity
    nlinarith
  calc _ = entry s m V (P 0) + entry s m V (P 1) + (ENNReal.ofReal (15/4 * (e * lam) * w) +
        (ENNReal.ofReal (cor * lam * w) + ENNReal.ofReal (15/4 * (e * lam) * w))) := by ring
    _ ≤ _ := add_le_add_right e1 _

/-- The passage through the chamber is as long as the shortcut, up to four joins. `near`: points of the tubes at the chamber are
within 2 e β w of the ends, in the old metric of the band. -/
theorem crosses (ha : a.Good r x t d δ₀ ε q I b T) (hr : r.Good) (hq : 0 < q.δ) (hξ : 0 ≤ ξ) (hw : 0 < w)
    (hm : P02.IsLocalLengthMetric m) {J : ℝ} (hW : P569.Weighted ξ ((a.recipe J).placed s) m m') {e lam lo' B : ℝ} (he : 0 < e)
    (hl : 0 < lam) (hlo : 16 * e ≤ lo') {P p : Fin 2 → Chart} (hj : Joined a x s w m' d (e * lam) p)
    (hlarge : ENNReal.ofReal (lo' * (lam * Real.exp (-(ξ * b))) * w) ≤ P02.internalDistance m (coord s ⁻¹' r.Bd) (p 0) (p 1))
    (near : ∀ j z, coord s z ∈ a.N j → coord s z ∈ closure a.S →
      P02.internalDistance m (coord s ⁻¹' r.Bd) z (p j) ≤ ENNReal.ofReal (2 * e * (lam * Real.exp (-(ξ * b))) * w))
    {L : ℝ} {γ : C(ℝ, Chart)} (hγ : S18.ArcGeodesic m' V (P 0) (P 1) L γ) {u v : ℝ} (h0 : 0 ≤ u) (huv : u ≤ v) (h1 : v ≤ L)
    (hB : v - u ≤ B * lam * w) {i j : Fin 2} (hij : i ≠ j) (hi : coord s (γ u) ∈ a.N i) (hj' : coord s (γ v) ∈ a.N j)
    (hS : ∀ y ∈ Icc u v, coord s (γ y) ∈ closure a.S) (hN : ∀ y ∈ Ioo u v, ∀ j, coord s (γ y) ∉ a.N j) :
    ∃ s' t' : ℝ, 0 ≤ s' ∧ s' ≤ t' ∧ t' ≤ L ∧ t' - s' ≤ B * (w * lam) ∧
      ENNReal.ofReal (Real.exp (ξ * b)) * P02.internalDistance m (coord s ⁻¹' r.Bd) (p 0) (p 1) ≤
        ENNReal.ofReal (t' - s' + 4 * e * (w * lam)) ∧
      ENNReal.ofReal (lo' * (w * lam) / 2) ≤ volume (Icc s' t' ∩ γ ⁻¹' (coord s ⁻¹' Metric.ball 0 4)) ∧
      ∃ y z : Chart, ((y = p 0 ∧ z = p 1) ∨ (y = p 1 ∧ z = p 0)) ∧
        P02.internalDistance m' (coord s ⁻¹' Metric.ball 0 4) (γ s') y ≤ ENNReal.ofReal (2 * e * (w * lam)) ∧
        P02.internalDistance m' (coord s ⁻¹' Metric.ball 0 4) z (γ t') ≤ ENNReal.ofReal (2 * e * (w * lam)) := by
  have hf := shift_continuous ha J s
  have hm' := weighted_metric hf hm hW
  have hexp : Real.exp (ξ * b) * Real.exp (-(ξ * b)) = 1 := by rw [← Real.exp_add]; simp
  have hlt : u < v := by
    refine huv.lt_of_ne fun h => ?_
    rw [← h] at hj'
    have hd : ∀ y, y ∈ a.N 0 → y ∈ a.N 1 → False := fun y h0 h1 => by
      have := ha.far y h0 y h1; rw [dist_self] at this; linarith
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · exact hd _ hi hj'
    · exact hd _ hj' hi
    · exact hij rfl
  -- the recipe is at least b along the passage
  have hge : ∀ y ∈ Icc u v, b ≤ (a.recipe J).placed s (γ y).1 := by
    have hc : IsClosed {y : ℝ | b ≤ (a.recipe J).placed s (γ y).1} :=
      isClosed_le continuous_const (hf.comp (continuous_subtype_val.comp γ.continuous))
    have hS' : closure a.S ⊆ {y | b ≤ a.g y} := closure_minimal ha.g_S (isClosed_le continuous_const ha.smooth_g.continuous)
    rw [← closure_Ioo hlt.ne]
    refine closure_minimal (fun y hy => ?_) hc
    have h2 : a.χ (coord s (γ y)) = 0 := by
      refine le_antisymm (not_lt.1 fun hpos => ?_) (ha.nonneg _)
      obtain ⟨k, hk⟩ := (ha.positive _).1 hpos
      exact hN y hy k (subset_closure hk)
    have h3 : b ≤ a.g (coord s (γ y)) := hS' (hS y (Ioo_subset_Icc_self hy))
    change b ≤ a.g (coord s (γ y)) - J * a.χ (coord s (γ y))
    rw [h2]; simpa using h3
  have hmid : ENNReal.ofReal (Real.exp (ξ * b)) * P02.internalDistance m (coord s ⁻¹' r.Bd) (γ u) (γ v) ≤ ENNReal.ofReal (v - u) := by
    refine le_trans ?_ (arc_length hm' hγ h0 huv h1)
    refine le_trans (mul_le_mul_right ?_ _) (weighted_length_ge hξ hf hm hW fun t => hge _ (arc_time huv t))
    have h := internal_le (d := m) (arc γ u v) (A := coord s ⁻¹' r.Bd) fun t => ha.band (hS _ (arc_time huv t))
    rwa [arc_zero, arc_one] at h
  have scale (z : ℝ) : ENNReal.ofReal (Real.exp (ξ * b)) * ENNReal.ofReal (z * (lam * Real.exp (-(ξ * b))) * w) =
      ENNReal.ofReal (z * (w * lam)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    linear_combination (z * lam * w) * hexp
  have hnu := near i _ hi (hS u ⟨le_rfl, huv⟩)
  have hnv := near j _ hj' (hS v ⟨huv, le_rfl⟩)
  have hd : ENNReal.ofReal (Real.exp (ξ * b)) * P02.internalDistance m (coord s ⁻¹' r.Bd) (p i) (p j) ≤
      ENNReal.ofReal (v - u + 4 * e * (w * lam)) := by
    refine (mul_le_mul_right ((P46.internalDistance_triangle m hm _ _ (γ u) _).trans (add_le_add
      ((internal_symm hm _ _ _).le.trans hnu) ((P46.internalDistance_triangle m hm _ _ (γ v) _).trans (add_le_add le_rfl hnv)))) _).trans ?_
    rw [mul_add, mul_add, scale]
    refine (add_le_add le_rfl (add_le_add hmid le_rfl)).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (sub_nonneg.2 huv) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by have := sub_nonneg.2 huv; positivity)]
    congr 1; ring
  have hsym : P02.internalDistance m (coord s ⁻¹' r.Bd) (p i) (p j) = P02.internalDistance m (coord s ⁻¹' r.Bd) (p 0) (p 1) := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · rfl
    · exact internal_symm hm _ _ _
    · exact absurd rfl hij
  rw [hsym] at hd
  have hlen : lo' * (w * lam) ≤ v - u + 4 * e * (w * lam) := by
    have h := (mul_le_mul_right hlarge (ENNReal.ofReal (Real.exp (ξ * b)))).trans hd
    rw [scale] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by have := sub_nonneg.2 huv; positivity)).1 h
  have hin : Icc u v ∩ γ ⁻¹' (coord s ⁻¹' Metric.ball 0 4) = Icc u v := by
    refine inter_eq_left.2 fun y hy => ?_
    have := room_ball hr (ha.band (hS y hy))
    change coord s (γ y) ∈ Metric.ball 0 4
    rw [mem_ball_zero_iff]; linarith [this.2]
  have hlw : 0 < w * lam := by positivity
  refine ⟨u, v, h0, huv, h1, by linarith [show B * lam * w = B * (w * lam) by ring], hd, ?_, p i, p j, ?_, ?_, ?_⟩
  · rw [hin, Real.volume_Icc]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hij
  · refine (hj.tube i _ hi).trans (ENNReal.ofReal_le_ofReal ?_)
    nlinarith [mul_pos he hlw]
  · refine (internal_symm hm' _ _ _).le.trans ((hj.tube j _ hj').trans (ENNReal.ofReal_le_ofReal ?_))
    nlinarith [mul_pos he hlw]

end CriticalFK.P1877
