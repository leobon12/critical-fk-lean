import CriticalFK.P1953Tubes
import CriticalFK.P1877Plan

/-! P1953: `P1877.Gap3` (`P1877.Cheap`). `gate_join`: from the end p j of a shortcut to the tube j, through an open gate. `cap_join`:
from the circle of radius 2 to the tube. Together with `tube_cost`: `Gap3_of`. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1953
open I01 P567 H20 P1877

variable {lo hi : ℕ → ℝ} {ξ : ℝ} {a : Scene} {r : Room} {x t : Fin 2 → ℂ} {d δ₀ ε b T : ℝ} {q : Gates} {I : Finset (Fin q.n)}
  {s : S15.Shell} {w : ℝ} {m m' : P02.Distance Chart}

theorem part_mem (p : C(unitInterval, Chart)) (T : unitInterval) (u : unitInterval) : ∃ v ≤ T, P569.piece p 0 T.1 u = p v := by
  obtain ⟨h, e⟩ := piece_time p le_rfl T.2.1 T.2.2 u
  refine ⟨_, ?_, e⟩
  change (0:ℝ) + (T.1 - 0) * u.1 ≤ T.1
  have := T.2.1; have := u.2.2
  nlinarith

theorem part_zero (p : C(unitInterval, Chart)) (T : unitInterval) : P569.piece p 0 T.1 0 = p 0 :=
  piece_zero (a := 0) p

/-- The cost of the first part of a path, old and new. -/
theorem part_old {p : C(unitInterval, Chart)} {T : unitInterval} {A : Set Chart} (hA : ∀ u ≤ T, p u ∈ A) :
    P02.internalDistance m A (p 0) (p T) ≤ P02.curveLength m (P569.piece p 0 T.1) := by
  have h := internal_le (d := m) (P569.piece p 0 T.1) (A := A) fun u => by
    obtain ⟨v, hv, e⟩ := part_mem p T u; rw [e]; exact hA v hv
  rwa [part_zero, piece_one] at h

theorem part_new {f : ℂ → ℝ} {M : ℝ} (hξ : 0 ≤ ξ) (hf : Continuous f) (hm : P02.IsLocalLengthMetric m)
    (hW : P569.Weighted ξ f m m') {p : C(unitInterval, Chart)} {T : unitInterval} {A : Set Chart} (hA : ∀ u ≤ T, p u ∈ A)
    (hM : ∀ u ≤ T, f (p u).1 ≤ M) :
    P02.internalDistance m' A (p 0) (p T) ≤ ENNReal.ofReal (Real.exp (ξ * M)) * P02.curveLength m (P569.piece p 0 T.1) :=
  (part_old hA).trans (P569.weighted_length_le hξ hf hm hW fun u => by
    obtain ⟨v, hv, e⟩ := part_mem p T u; rw [e]; exact hM v hv)

/-- The first point of a path in a closed set; it is a limit of points outside. -/
theorem first_closed (p : C(unitInterval, Chart)) {M : Set ℂ} (hM : IsClosed M) (h0 : coord s (p 0) ∉ M) (h1 : coord s (p 1) ∈ M) :
    ∃ T : unitInterval, coord s (p T) ∈ M ∧ coord s (p T) ∈ closure Mᶜ ∧ (∀ u < T, coord s (p u) ∉ M) ∧
      ∀ u ≤ T, u ∈ closure (Iio T) := by
  have hc : Continuous fun u => coord s (p u) := (coord_continuous s).comp p.continuous
  obtain ⟨T, hT, hmin⟩ := (hM.preimage hc).isCompact.exists_isLeast ⟨1, h1⟩
  have hlt : ∀ u < T, coord s (p u) ∉ M := fun u hu h => absurd (hmin h) (not_le.2 hu)
  have hT0 : (0 : unitInterval) < T := by
    refine lt_of_le_of_ne T.2.1 fun h => h0 ?_
    have h : T = 0 := Subtype.ext (congrArg Subtype.val h).symm
    rw [← h]; exact hT
  have hcl : closure (Iio T) = Iic T := closure_Iio' ⟨0, hT0⟩
  refine ⟨T, hT, ?_, hlt, fun u hu => by rw [hcl]; exact hu⟩
  have h2 : T ∈ closure (Iio T) := by rw [hcl]; exact mem_Iic.2 le_rfl
  exact map_mem_closure (f := fun u => coord s (p u)) hc h2 hlt

/-- From the end p of a shortcut to a gate in the tube j. -/
theorem gate_join (hξ : 0 < ξ) (hr : r.Good) (ht : ∀ j, t j ∈ Metric.ball (r.tip j) r.R) {e lam : ℝ} (he : 0 < e)
    (hl : 0 < lam) {n₀ n : ℕ} (hmod : Moduli lo hi) (hn₀ : rad n₀ ≤ δ₀) (hρ : 0 < q.ρ)
    (hBd : ∀ i, Metric.closedBall (q.at' i) q.ρ ⊆ r.Bd) (ha : a.Good r x t d δ₀ ε q I b T)
    (n1 : rad n ≤ q.ρ / 8) (n2 : rad n ≤ lo n₀ / 8) (n3 : rad n ≤ e * (lam * Real.exp (-(ξ * b))) / 8) (n4 : q.h ≤ hi n)
    {J : ℝ} (hJ : 0 ≤ J) (hs : Full s) (hw : 0 < w) (hm : P02.IsLocalLengthMetric m) (hf : Fits lo hi s w m)
    (hW : P569.Weighted ξ ((a.recipe J).placed s) m m') {p : Fin 2 → Chart} (hp : Tips r s w m (e * (lam * Real.exp (-(ξ * b)))) p)
    (hopen : ∀ (i : Fin q.n) (y : Chart), coord s y = q.at' i →
      P02.internalDistance m (coord s ⁻¹' r.Bd) y (p (q.side i)) + ENNReal.ofReal (lo n₀ / 2 * w) ≤
        ENNReal.ofReal (e * (lam * Real.exp (-(ξ * b))) * w) → i ∈ I) (j : Fin 2) :
    ∃ z : Chart, coord s z ∈ a.N j ∧
      P02.internalDistance m' (coord s ⁻¹' Metric.ball 0 4) z (p j) ≤ ENNReal.ofReal (9/8 * (e * lam) * w) := by
  have hcont := shift_continuous ha J s
  have hm' := weighted_metric hcont hm hW
  have hexp : Real.exp (ξ * b) * Real.exp (-(ξ * b)) = 1 := by rw [← Real.exp_add]; simp
  set β := lam * Real.exp (-(ξ * b)) with hβ
  have hβ0 : 0 < β := by positivity
  have hE := Real.exp_pos (ξ * b)
  have hlo := (hmod n₀).1
  have rn := rad_pos n
  have hBd4 : r.Bd ⊆ Metric.ball 0 4 := fun v hv => by
    have := (room_ball hr hv).2; rw [mem_ball_zero_iff]; linarith
  have hBdz : r.Bd ⊆ zone := fun v hv => by
    have := room_ball hr hv; exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hQ : Metric.ball (r.tip j) r.Q ⊆ r.Bd := Metric.ball_subset_closedBall.trans (hr.tips j)
  have small (v : ℂ) (hv : a.g v ≤ b) : a.g v - J * a.χ v ≤ b := by
    linarith [mul_nonneg hJ (ha.nonneg v)]
  -- an old path from p j to t j
  obtain ⟨zt, hzt⟩ := hs.2 (t j) (by
    have := (room_ball hr (hQ (Metric.ball_subset_ball hr.wide (ht j)))).2; linarith)
  have hcost : P02.internalDistance m (coord s ⁻¹' Metric.ball (r.tip j) r.Q) (p j) zt <
      ENNReal.ofReal ((e * β + lo n₀ / 8) * w) := by
    rw [internal_symm hm]
    refine ((hp j).2.2 zt (hzt ▸ ht j)).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_)
    exact mul_lt_mul_of_pos_right (by linarith) hw
  obtain ⟨c, c0, c1, cQ, cl⟩ := exists_curve hcost
  have hδ : 0 < δ₀ := (rad_pos n₀).trans_le hn₀
  obtain ⟨S, hS, hS', hbefore, hlim⟩ := first_closed (s := s) c (ha.closed_M j)
    (by rw [c0]; exact fun h => disjoint_left.1 (ha.room_M j) h (subset_closure (hp j).2.1))
    (by rw [c1, hzt]; exact ha.deep j (Metric.mem_ball_self hδ))
  obtain ⟨i, hij, hi'⟩ := ha.rim j _ ⟨⟨hS, hS'⟩, cQ S⟩
  -- the rest of the path is not short
  have hfar : δ₀ ≤ dist (coord s (c S)) (t j) := by
    by_contra h
    rw [closure_compl] at hS'
    exact hS' (interior_maximal (ha.deep j) Metric.isOpen_ball (Metric.mem_ball.2 (not_le.1 h)))
  have rest : ENNReal.ofReal (lo n₀ * w) ≤ P02.curveLength m (P569.piece c S.1 1) := by
    have h1 : P569.piece c S.1 1 1 = zt := (piece_one (b := 1) c).trans c1
    have h := length_ge_dist hm (P569.piece c S.1 1)
    rw [piece_zero c, h1] at h
    exact ((hf n₀ _ (hBdz (hQ (cQ S))) zt).1 (by rw [hzt]; exact hn₀.trans hfar)).trans h
  have hsum := (P569.pieces_le hm c S.2.1 (le_refl S.1) S.2.2).trans_lt cl
  have first : P02.curveLength m (P569.piece c 0 S.1) + ENNReal.ofReal (lo n₀ * w) ≤ ENNReal.ofReal ((e * β + lo n₀ / 8) * w) :=
    (add_le_add le_rfl rest).trans hsum.le
  -- the gate
  have hgB := hBd i (Metric.mem_closedBall_self hρ.le)
  obtain ⟨z, hz⟩ := hs.2 (q.at' i) (by have := (room_ball hr hgB).2; linarith)
  have hball (R : ℝ) (hR : rad n ≤ R) : P02.internalDistance m (coord s ⁻¹' Metric.ball (q.at' i) R) z (c S) ≤
      ENNReal.ofReal (rad n * w) :=
    hf.join (hz ▸ hBdz hgB) (by rw [hz, dist_comm]; exact hi'.trans n4) (hz ▸ Metric.ball_subset_ball hR)
  have hiI : i ∈ I := by
    refine hopen i z hz ?_
    rw [hij]
    have h1 : P02.internalDistance m (coord s ⁻¹' r.Bd) z (c S) ≤ ENNReal.ofReal (rad n * w) :=
      (internal_mono (preimage_mono (Metric.ball_subset_closedBall.trans (hBd i))) _ _).trans (hball q.ρ (by linarith))
    have h2 : P02.internalDistance m (coord s ⁻¹' r.Bd) (c S) (p j) ≤ P02.curveLength m (P569.piece c 0 S.1) := by
      rw [internal_symm hm, ← c0]
      exact part_old fun u _ => hQ (cQ u)
    have h3 : P02.internalDistance m (coord s ⁻¹' r.Bd) z (p j) + ENNReal.ofReal (lo n₀ / 2 * w) + ENNReal.ofReal (lo n₀ / 2 * w) ≤
        ENNReal.ofReal (e * β * w) + ENNReal.ofReal (lo n₀ / 2 * w) := by
      calc _ = P02.internalDistance m (coord s ⁻¹' r.Bd) z (p j) + ENNReal.ofReal (lo n₀ * w) := by
            rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 2; ring
        _ ≤ ENNReal.ofReal (rad n * w) + (P02.curveLength m (P569.piece c 0 S.1) + ENNReal.ofReal (lo n₀ * w)) := by
            rw [← add_assoc]
            exact add_le_add ((P46.internalDistance_triangle m hm _ _ (c S) _).trans (add_le_add h1 h2)) le_rfl
        _ ≤ ENNReal.ofReal (rad n * w) + ENNReal.ofReal ((e * β + lo n₀ / 8) * w) := add_le_add le_rfl first
        _ ≤ _ := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have := mul_le_mul_of_nonneg_right n2 hw.le
            have : 0 < lo n₀ * w := by positivity
            linarith
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h3
  refine ⟨z, by rw [hz, ← hij]; exact ha.gate_tube i, ?_⟩
  -- new costs
  have g1 : P02.internalDistance m' (coord s ⁻¹' Metric.ball 0 4) z (c S) ≤ ENNReal.ofReal (1/8 * (e * lam) * w) := by
    have hsub : Metric.ball (q.at' i) (q.ρ / 2) ⊆ Metric.ball 0 4 :=
      ((Metric.ball_subset_ball (by linarith)).trans (Metric.ball_subset_closedBall.trans (hBd i))).trans hBd4
    refine (internal_mono (preimage_mono hsub) _ _).trans ((internal_le_weight (M := b) hξ.le hcont hm hW
      (fun u hu => small _ (ha.gate_free i hiI _ hu)) _ _).trans ((mul_le_mul_right (hball _ (by linarith)) _).trans ?_))
    rw [← ENNReal.ofReal_mul hE.le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc Real.exp (ξ * b) * (rad n * w) ≤ Real.exp (ξ * b) * (e * β / 8 * w) := by gcongr
      _ = _ := by rw [hβ]; linear_combination (e * lam * w / 8) * hexp
  have g2 : P02.internalDistance m' (coord s ⁻¹' Metric.ball 0 4) (c S) (p j) ≤ ENNReal.ofReal (e * lam * w) := by
    rw [internal_symm hm', ← c0]
    refine (part_new (M := b) hξ.le hcont hm hW (fun u _ => hBd4 (hQ (cQ u))) fun u hu => ?_).trans ?_
    · have hcl : IsClosed {u : unitInterval | (a.recipe J).placed s (c u).1 ≤ b} :=
        isClosed_le (hcont.comp (continuous_subtype_val.comp c.continuous)) continuous_const
      exact closure_minimal (fun v hv => small _ (ha.free j _ (cQ v) (hbefore v hv))) hcl (hlim u hu)
    · have h4 : P02.curveLength m (P569.piece c 0 S.1) ≤ ENNReal.ofReal (e * β * w) := by
        have : P02.curveLength m (P569.piece c 0 S.1) + ENNReal.ofReal (lo n₀ * w) ≤
            ENNReal.ofReal (e * β * w) + ENNReal.ofReal (lo n₀ * w) := by
          refine first.trans ?_
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have : 0 < lo n₀ * w := by positivity
          linarith
        exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 this
      refine (mul_le_mul_right h4 _).trans ?_
      rw [← ENNReal.ofReal_mul hE.le]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      rw [hβ]; linear_combination (e * lam * w) * hexp
  refine (P46.internalDistance_triangle m' hm' _ _ (c S) _).trans ((add_le_add g1 g2).trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

/-- The moduli are consistent: the reach `hi n` is smaller than the radius `rad n`. -/
theorem reach_lt (hs : Full s) (hf : Fits lo hi s w m) (n : ℕ) : hi n < rad n := by
  by_contra h
  have rn := rad_pos n
  obtain ⟨y, hy⟩ := hs.2 2 (by norm_num)
  have hn : ‖(2:ℂ) + (rad n : ℂ)‖ = 2 + rad n := by
    rw [show (2:ℂ) + (rad n : ℂ) = ((2 + rad n : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  obtain ⟨z, hz⟩ := hs.2 (2 + (rad n : ℂ)) (by rw [hn]; linarith [rad_le n])
  have hd : dist (coord s y) (coord s z) = rad n := by
    rw [hy, hz, dist_eq_norm, sub_add_cancel_left, norm_neg, Complex.norm_real, Real.norm_of_nonneg rn.le]
  have h1 := (hf n y (by rw [hy]; norm_num [zone]) z).2 (by rw [hd]; exact not_lt.1 h)
  obtain ⟨c, -, c1, cA, -⟩ := exists_curve (h1.trans_lt ENNReal.ofReal_lt_top)
  have h2 := Metric.mem_ball.1 (cA 1)
  rw [c1, dist_comm, hd] at h2
  exact lt_irrefl _ h2

/-- From the circle to the tube. -/
theorem cap_join (hξ : 0 < ξ) {κ : ℝ} (hκ : 0 < κ) {n : ℕ} (ha : a.Good r x t d δ₀ ε q I b T)
    (n1 : rad n ≤ κ / 2) (n2 : rad n ≤ d / 2) (n3 : ε ≤ hi n)
    {J : ℝ} (hJ : 0 ≤ J) (hs : Full s) (hw : 0 < w) (hm : P02.IsLocalLengthMetric m) (hf : Fits lo hi s w m)
    (hW : P569.Weighted ξ ((a.recipe J).placed s) m m') (j : Fin 2) (y : Chart) (hy : ‖coord s y‖ = 2)
    (hyx : dist (coord s y) (x j) ≤ d) :
    ∃ z, coord s z ∈ a.N j ∧ P02.internalDistance m' (coord s ⁻¹' Metric.ball 0 4) y z ≤ ENNReal.ofReal (κ * w) := by
  obtain ⟨ϱ, h1, h2, hg, hN⟩ := ha.cap_in
  have hreach := reach_lt hs hf n
  have hϱ : 0 < ϱ := by linarith [rad_le n]
  have hnorm : ‖((ϱ / 2 : ℝ) : ℂ) * coord s y‖ = ϱ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hy]; ring
  obtain ⟨v, hv⟩ := hs.2 (((ϱ / 2 : ℝ) : ℂ) * coord s y) (by rw [hnorm]; linarith)
  have hdist : dist (coord s y) (coord s v) ≤ hi n := by
    have : coord s y - coord s v = ((1 - ϱ / 2 : ℝ) : ℂ) * coord s y := by rw [hv]; push_cast; ring
    rw [dist_eq_norm, this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hy]
    linarith
  have hold := hf.join (n := n) (y := y) (z := v) ⟨by linarith, by linarith⟩ hdist Subset.rfl
  obtain ⟨c, c0, c1, cA, cl⟩ := exists_curve (hold.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (show rad n * w < κ * w from mul_lt_mul_of_pos_right (by linarith) hw)))
  obtain ⟨S, hS, hbefore⟩ := first_in (s := s) c (R := ϱ) (by rw [c0, hy]; exact h2) ⟨1, by rw [c1, hv, hnorm]⟩
  refine ⟨c S, hN j _ ?_ hS, ?_⟩
  · have h3 := Metric.mem_ball.1 (cA S)
    linarith [dist_triangle (coord s (c S)) (coord s y) (x j)]
  · have h4 := part_new (M := 0) (T := S) (A := coord s ⁻¹' Metric.ball 0 4) hξ.le (shift_continuous ha J s) hm hW (p := c)
      (fun u _ => ball_four (by rw [hy]; norm_num) ((rad_le n).trans (by norm_num)) (cA u)) (fun u hu => by
        have h5 : ϱ ≤ ‖coord s (c u)‖ := by
          rcases hu.eq_or_lt with h | h
          · rw [h, hS]
          · exact (hbefore u h).le
        change a.g (coord s (c u)) - J * a.χ (coord s (c u)) ≤ 0
        rw [hg _ h5]
        linarith [mul_nonneg hJ (ha.nonneg (coord s (c u)))])
    rw [c0] at h4
    refine h4.trans ?_
    simp only [mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    exact (le_self_add.trans (P569.pieces_le hm c S.2.1 (le_refl S.1) S.2.2)).trans cl.le

/-- **`P1877.Gap3`: the joins of one recipe.** -/
theorem Gap3_of : CriticalFK.P1877.Gap3 := by
  intro ξ lo hi r x t d δ₀ ε e lam b T q I a n₀ hξ hmod hr _ _ ht he hl hn₀ hρ _ _ hBd ha ⟨k, k1, k2, k3⟩ ⟨n, n1, n2, n3, _, n5⟩
  have hel : 0 < e * lam := by positivity
  choose J₀ hJ0 hJ using fun j => tube_cost hξ hmod ha (c := e * lam / 2) (by positivity) j
  refine ⟨max (J₀ 0) (J₀ 1), le_max_of_le_left (hJ0 0), fun J hJJ s w m m' hs hw hm hf hW p hp hopen => ?_⟩
  have hle (j : Fin 2) : J₀ j ≤ J := by
    fin_cases j
    · exact (le_max_left _ _).trans hJJ
    · exact (le_max_right _ _).trans hJJ
  have hJpos : 0 ≤ J := (hJ0 0).trans (hle 0)
  refine ⟨fun j z hz => ?_, fun j y hy hyx => cap_join hξ hel ha k1 k2 k3 hJpos hs hw hm hf hW j y hy hyx⟩
  obtain ⟨z', hz', h1⟩ := gate_join hξ hr ht he hl hmod hn₀ hρ hBd ha n1 n2 n3 n5 hJpos hs hw hm hf hW hp hopen j
  have hm' := weighted_metric (shift_continuous ha J s) hm hW
  refine (P46.internalDistance_triangle m' hm' _ _ z' _).trans
    ((add_le_add (hJ j J (hle j) s w m m' hs hw hm hf hW z z' hz hz') h1).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have : 0 < e * lam * w := by positivity
  linarith

end CriticalFK.P1953

#print axioms CriticalFK.P1953.Gap3_of
