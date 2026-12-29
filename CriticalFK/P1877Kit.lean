import CriticalFK.P1877Cross

/-! P1877: the finite kit of one chamber. For fixed arrival points x 0, x 1, a fixed room and a fixed height b there are finitely many
recipes, one for each set I of open gates; the right set is read from finitely many distances of the old metric. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1877
open I01 P567 H20

theorem chart_nonempty : Nonempty Chart := by
  obtain ⟨z, hz⟩ := prototypeChart.2
  exact ⟨⟨z, hz⟩⟩

/-- The chart point with coordinate v. -/
def point (s : S15.Shell) (v : ℂ) : Chart := if h : ∃ z : Chart, coord s z = v then h.choose else chart_nonempty.some

theorem coord_point {s : S15.Shell} (hs : Full s) {v : ℂ} (hv : ‖v‖ ≤ 4) : coord s (point s v) = v := by
  have h := hs.2 v hv
  rw [point, dite_eq_left h]; exact h.choose_spec

theorem coord_inj {s : S15.Shell} (hs : 0 < s.radius) {y z : Chart} (h : coord s y = coord s z) : y = z :=
  Subtype.ext (by rw [← coord_place hs y, ← coord_place hs z, h])

/-- Gates g i on the sides `side i`, reference points Y j in the tip balls, a threshold θ, a recipe for each set of open gates. -/
structure Kit where
  N : ℕ
  g : Fin N → ℂ
  side : Fin N → Fin 2
  Y : Fin 2 → Finset ℂ
  θ : ℝ
  R : Finset (Fin N) → S18.Recipe

/-- I is the set of gates which are close to all reference points of their side, in the old metric of the band. -/
def Kit.OpenAt (k : Kit) (Bd : Set ℂ) (s : S15.Shell) (w : ℝ) (m : P02.Distance Chart) (I : Finset (Fin k.N)) : Prop :=
  ∀ i, i ∈ I ↔ ∀ v ∈ k.Y (k.side i), P02.internalDistance m (coord s ⁻¹' Bd) (point s (k.g i)) (point s v) ≤ ENNReal.ofReal (k.θ * w)

/-- What is used of a kit. -/
structure Kit.Good (k : Kit) (r : Room) (x : Fin 2 → ℂ) (ξ : ℝ) (lo hi : ℕ → ℝ) (d e cor lo' lam b : ℝ) : Prop where
  ok : ∀ I, RecipeOK (k.R I) ∧ S16.ConstantNear (closure r.V) (k.R I).shift b
  effect : ∀ (s : S15.Shell) (w : ℝ) (m m' : P02.Distance Chart) (V : Set Chart) (P p : Fin 2 → Chart) (I : Finset (Fin k.N)),
    Full s → 0 < w → P02.IsLocalLengthMetric m → Fits lo hi s w m → Anchors lo x s w m V d (e * lam) P →
    Fit r s w m lo' e cor (lam * Real.exp (-(ξ * b))) p → k.OpenAt r.Bd s w m I → P569.Weighted ξ ((k.R I).placed s) m m' →
    Crosses m' (coord s ⁻¹' Metric.ball 0 4) V (P 0) (P 1) (p 0) (p 1)
      (ENNReal.ofReal (Real.exp (ξ * b)) * P02.internalDistance m (coord s ⁻¹' r.Bd) (p 0) (p 1)) (cor + 8 * e) lo' e (w * lam)

theorem ofReal_drop {A : ℝ≥0∞} {u v w : ℝ} (hv : 0 ≤ v) (h : A + ENNReal.ofReal v ≤ ENNReal.ofReal u) (hw : u - v ≤ w) :
    A ≤ ENNReal.ofReal w := by
  have h1 : A ≤ ENNReal.ofReal u - ENNReal.ofReal v := ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top h
  rw [← ENNReal.ofReal_sub u hv] at h1
  exact h1.trans (ENNReal.ofReal_le_ofReal hw)

theorem kit (hA : Access) (hS : Scenes) (hC : Cheap) (hP : Passage) {ξ : ℝ} {lo hi : ℕ → ℝ} (hξ : 0 < ξ) (hmod : Moduli lo hi)
    {r : Room} (hr : r.Good) {x : Fin 2 → ℂ} (hx : ∀ j, ‖x j‖ = 2) {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/40) (h8 : 8 * d ≤ dist (x 0) (x 1))
    {e cor lo' lam : ℝ} (b : ℝ) (he : 0 < e) (hc : 0 < cor) (hlam : 0 < lam) (hlo : 16 * e ≤ lo')
    (hLam : (cor + 8 * e) * lam + 2 * (e * lam) ≤ lo 0 / 2) (h10 : ∃ n, rad n ≤ lo 0 / 8 ∧ 10 * d ≤ hi n) :
    ∃ k : Kit, k.Good r x ξ lo hi d e cor lo' lam b := by
  obtain ⟨W, hW⟩ := hA r x hr hx (dist_pos.1 (by linarith))
  obtain ⟨t, δ₀, μ, hδ₀, hμ, ht, H⟩ := hS r x W d hr hx hW hd hd' h8
  obtain ⟨n₀, hn₀⟩ := exists_rad hδ₀
  have hl₀ := (hmod n₀).1
  set β := lam * Real.exp (-(ξ * b)) with hβdef
  have hβ : 0 < β := mul_pos hlam (Real.exp_pos _)
  have hR := hr.pos
  obtain ⟨nc, hnc⟩ := exists_rad (lt_min (show 0 < e * lam / 2 by positivity) (show 0 < d / 2 by positivity))
  obtain ⟨ng, hng⟩ := exists_rad (lt_min hμ (show 0 < lo n₀ / 16 by positivity))
  -- room of the larger tip balls in the band
  have hroom : ∀ j, ∃ κ, 0 < κ ∧ ∀ v ∈ Metric.ball (r.tip j) r.R, Metric.ball v κ ⊆ r.Bd := fun j => by
    obtain ⟨κ, hκ, h⟩ := (isCompact_closedBall (r.tip j) r.Q).exists_thickening_subset_open hr.open_Bd (hr.tips j)
    exact ⟨κ, hκ, fun v hv => (Metric.ball_subset_thickening
      (Metric.ball_subset_closedBall (Metric.ball_subset_ball hr.wide hv)) κ).trans h⟩
  choose κ hκ hκB using hroom
  obtain ⟨ny, hny⟩ := exists_rad (lt_min (lt_min (hκ 0) (hκ 1)) (show 0 < lo n₀ / 16 by positivity))
  obtain ⟨ρ, hρ, hρε, H⟩ := H (min (hi nc) (hi ng)) (lt_min (hmod nc).2 (hmod ng).2)
  obtain ⟨nh, hnh⟩ := exists_rad (lt_min (show 0 < ρ / 8 by positivity) (lt_min (show 0 < lo n₀ / 8 by positivity)
    (show 0 < e * β / 8 by positivity)))
  obtain ⟨q, hqρ, ⟨hqh, hqh0, hqδ, hqB⟩, H⟩ := H (min (ρ / 8) (hi nh)) (lt_min (by positivity) (hmod nh).2)
  obtain ⟨nd, hnd⟩ := exists_rad hqδ
  have hLpos : 0 < (cor + 8 * e) * lam := by positivity
  obtain ⟨T, hT, hTL⟩ : ∃ T : ℝ, 0 < T ∧ (cor + 8 * e) * lam < Real.exp (ξ * T) * lo nd := by
    have h1 := (hmod nd).1
    refine ⟨(cor + 8 * e) * lam / (lo nd * ξ), by positivity, ?_⟩
    have h2 := Real.add_one_le_exp (ξ * ((cor + 8 * e) * lam / (lo nd * ξ)))
    have h3 : ξ * ((cor + 8 * e) * lam / (lo nd * ξ)) = (cor + 8 * e) * lam / lo nd := by field_simp
    rw [h3] at h2 ⊢
    calc (cor + 8 * e) * lam = (cor + 8 * e) * lam / lo nd * lo nd := by field_simp
      _ < _ := mul_lt_mul_of_pos_right (by linarith) h1
  choose a ha using fun I => H I b T
  have hcheap := fun I => hC ξ lo hi r x t d δ₀ _ e lam b T q I (a I) n₀ hξ hmod hr hx hd ht he hlam hn₀ (by rw [hqρ]; exact hρ) hqh hqδ
    (fun i => (hqB i).1) (ha I) ⟨nc, hnc.trans (min_le_left _ _), hnc.trans (min_le_right _ _), min_le_left _ _⟩
    ⟨nh, by rw [hqρ]; exact hnh.trans (min_le_left _ _), hnh.trans ((min_le_right _ _).trans (min_le_left _ _)),
      hnh.trans ((min_le_right _ _).trans (min_le_right _ _)), by rw [hqρ]; exact hqh0.trans (min_le_left _ _),
      hqh0.trans (min_le_right _ _)⟩
  choose J hJ0 hJ using hcheap
  have hnet : ∀ j, ∃ Y : Finset ℂ, (∀ v ∈ Y, v ∈ Metric.ball (r.tip j) r.R) ∧
      ∀ v ∈ Metric.ball (r.tip j) r.R, ∃ y ∈ Y, dist v y < hi ny := fun j => by
    obtain ⟨Y, h1, h2, h3⟩ := Metric.finite_approx_of_totallyBounded
      ((isCompact_closedBall (r.tip j) r.R).totallyBounded.subset Metric.ball_subset_closedBall) (hi ny) (hmod ny).2
    exact ⟨h2.toFinset, fun v hv => h1 (h2.mem_toFinset.1 hv), fun v hv => by
      obtain ⟨y, hy, hy'⟩ := mem_iUnion₂.1 (h3 hv)
      exact ⟨y, h2.mem_toFinset.2 hy, hy'⟩⟩
  choose Y hY1 hY2 using hnet
  refine ⟨⟨q.n, q.at', q.side, Y, 2 * (e * β) - lo n₀ / 4, fun I => (a I).recipe (J I)⟩, fun I => recipe_ok (ha I) _, ?_⟩
  intro s w m m' V P p I hs hw hm hf hPa hF hO hWt
  have hB := room_ball hr
  have hBn : ∀ v ∈ r.Bd, ‖v‖ ≤ 4 ∧ v ∈ zone := fun v hv => by
    have := hB hv; exact ⟨by linarith [this.2], by linarith [this.1], by linarith [this.2]⟩
  have htipB : ∀ j, Metric.ball (r.tip j) r.Q ⊆ r.Bd := fun j => Metric.ball_subset_closedBall.trans (hr.tips j)
  have hsmall : ∀ j, Metric.ball (r.tip j) r.R ⊆ Metric.ball (r.tip j) r.Q := fun j => Metric.ball_subset_ball hr.wide
  have hgB : ∀ i, q.at' i ∈ r.Bd := fun i => (hqB i).2 (Metric.mem_ball_self hμ)
  -- the depth of the inner end is at most e β
  have hdeep : lo n₀ ≤ e * β := by
    have h1 := hBn _ (htipB 0 (hsmall 0 (ht 0)))
    have h2 := coord_point hs h1.1
    have h3 := (hF.tips 0).2.2 (point s (t 0)) (by rw [h2]; exact ht 0)
    have h4 : ENNReal.ofReal (lo n₀ * w) ≤ m (point s (t 0), p 0) := (hf n₀ _ (by rw [h2]; exact h1.2) _).1 (by
      rw [h2]
      by_contra hlt
      refine disjoint_left.1 ((ha I).room_M 0) ((ha I).deep 0 ?_) (subset_closure (hF.tips 0).2.1)
      rw [Metric.mem_ball, dist_comm]; exact (not_le.1 hlt).trans_le hn₀)
    have h5 := (h4.trans (P02.distance_le_internalDistance m hm _ _ _)).trans h3
    exact le_of_mul_le_mul_right ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h5) hw
  have tri := P46.internalDistance_triangle m hm (coord s ⁻¹' r.Bd)
  -- gates close to their end are open
  have hopen : ∀ (i : Fin q.n) (y : Chart), coord s y = q.at' i →
      P02.internalDistance m (coord s ⁻¹' r.Bd) y (p (q.side i)) + ENNReal.ofReal (lo n₀ / 2 * w) ≤ ENNReal.ofReal (e * β * w) → i ∈ I := by
    intro i y hy h
    refine (hO i).2 fun v hv => ?_
    have hy' : point s (q.at' i) = y := coord_inj hs.1 (by rw [coord_point hs (hBn _ (hgB i)).1, hy])
    have hv' := hY1 _ v hv
    have h1 := (hF.tips (q.side i)).2.2 (point s v) (by rw [coord_point hs (hBn _ (htipB _ (hsmall _ hv'))).1]; exact hv')
    change P02.internalDistance m (coord s ⁻¹' r.Bd) (point s (q.at' i)) (point s v) ≤ ENNReal.ofReal ((2 * (e * β) - lo n₀ / 4) * w)
    rw [hy']
    refine ofReal_drop (u := 2 * (e * β) * w) (v := lo n₀ / 2 * w) (by positivity) ?_ (by nlinarith)
    calc _ ≤ P02.internalDistance m (coord s ⁻¹' r.Bd) y (p (q.side i)) + ENNReal.ofReal (e * β * w) + ENNReal.ofReal (lo n₀ / 2 * w) := by
          refine add_le_add ((tri y (p (q.side i)) _).trans (add_le_add le_rfl ?_)) le_rfl
          rw [internal_symm hm]
          exact (internal_mono (preimage_mono (htipB _)) _ _).trans h1
      _ = P02.internalDistance m (coord s ⁻¹' r.Bd) y (p (q.side i)) + ENNReal.ofReal (lo n₀ / 2 * w) + ENNReal.ofReal (e * β * w) := by ring
      _ ≤ ENNReal.ofReal (e * β * w) + ENNReal.ofReal (e * β * w) := add_le_add h le_rfl
      _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  -- points of the tubes at the chamber are close to the ends
  have near : ∀ j y, coord s y ∈ (a I).N j → coord s y ∈ closure (a I).S →
      P02.internalDistance m (coord s ⁻¹' r.Bd) y (p j) ≤ ENNReal.ofReal (2 * e * β * w) := by
    intro j y h1 h2
    obtain ⟨i, hi, rfl, hyi⟩ := (ha I).gate_out j _ ⟨h1, h2⟩
    have hg := coord_point hs (hBn _ (hgB i)).1
    obtain ⟨v, hv, hpv⟩ := hY2 (q.side i) _ (hF.tips (q.side i)).1
    have hv' := hY1 _ v hv
    have hvp := coord_point hs (hBn _ (htipB _ (hsmall _ hv'))).1
    have b1 : P02.internalDistance m (coord s ⁻¹' r.Bd) (point s (q.at' i)) y ≤ ENNReal.ofReal (rad ng * w) := by
      refine hf.join (by rw [hg]; exact (hBn _ (hgB i)).2) ?_ ?_
      · rw [hg, dist_comm]; exact hyi.trans (by rw [hqρ]; exact hρε.trans (min_le_right _ _))
      · rw [hg]; exact (Metric.ball_subset_ball (hng.trans (min_le_left _ _))).trans (hqB i).2
    have b2 : P02.internalDistance m (coord s ⁻¹' r.Bd) (p (q.side i)) (point s v) ≤ ENNReal.ofReal (rad ny * w) := by
      refine hf.join (hBn _ (hr.sub (subset_closure (hF.tips _).2.1))).2 (by rw [hvp]; exact hpv.le) ?_
      refine (Metric.ball_subset_ball ?_).trans (hκB (q.side i) _ (hF.tips (q.side i)).1)
      refine (hny.trans (min_le_left _ _)).trans ?_
      generalize q.side i = l
      fin_cases l
      · exact min_le_left _ _
      · exact min_le_right _ _
    have b3 : P02.internalDistance m (coord s ⁻¹' r.Bd) (point s (q.at' i)) (point s v) ≤
        ENNReal.ofReal ((2 * (e * β) - lo n₀ / 4) * w) := (hO i).1 hi v hv
    have k1 := hng.trans (min_le_right _ _)
    have k2 := hny.trans (min_le_right _ _)
    have p1 := rad_pos ng
    have p2 := rad_pos ny
    refine (tri y (point s (q.at' i)) _).trans ((add_le_add ((internal_symm hm _ _ _).le.trans b1)
      ((tri _ (point s v) _).trans (add_le_add b3 ((internal_symm hm _ _ _).le.trans b2)))).trans ?_)
    have p3 : 0 ≤ 2 * (e * β) - lo n₀ / 4 := by linarith
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith
  obtain ⟨j1, j2⟩ := hJ I (J I) le_rfl s w m m' hs hw hm hf hWt p hF.tips hopen
  have hjoin : Joined (a I) x s w m' d (e * lam) p := ⟨j1, j2⟩
  have hnew := new_path (ha I) hr hξ.le hw hm hWt he hc hlam hPa hjoin hF
  intro L γ hγ
  obtain ⟨u, v, h0, huv, h1, huB, ⟨i, j, hij, hi, hj⟩, hSc, hN⟩ := hP ξ lo hi r x t d δ₀ _ b T ((cor + 8 * e) * lam) (e * lam) q I (a I)
    hξ hmod hr hx hd hqδ (ha I) hT hLpos (by positivity) hLam h10 ⟨nd, hnd, hTL⟩ (J I) (hJ0 I) s w m m' hs hw hm hf hWt V P hPa.open_V
    hPa.disk hPa.out hPa.hits hPa.bounded hPa.old hnew L γ hγ
  exact crosses (ha I) hr hqδ hξ.le hw hm hWt he hlam hlo hjoin hF.large near hγ h0 huv h1 huB hij hi hj hSc hN

end CriticalFK.P1877
