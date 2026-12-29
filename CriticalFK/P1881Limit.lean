import CriticalFK.P1881Local
import CriticalFK.P662
import CriticalFK.P142Link

/-! P1881: the limits of the scaled routes from splits which are not pinched are fine paths (`P661.limPath` of the corner law, or zero).
The first theorem is `P1661.route_converges` with the limit law written down (same proof). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1881
open F14 S08 GMCTilings P1661

theorem zero_fine : Fine zeroPath := by
  intro s t a s' t' a' h0 h0' h h' ha
  have hz : ∀ x, zeroPath x s = 0 := fun x => by fin_cases s <;> rfl
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h0⟩
  unfold JumpAt at h
  simp only [hz, zero_sub] at h
  have := tendsto_nhds_unique h tendsto_const_nhds
  exact absurd (neg_eq_zero.1 this) ha

/-- The side of a coordinate. -/
def sideOf (s : Fin 2) : S07.Side := if s = 0 then .left else .right

theorem sideOf_inj {s s' : Fin 2} (h : sideOf s = sideOf s') : s = s' := by
  fin_cases s <;> fin_cases s' <;> simp_all [sideOf]

theorem lim_coord (v : S07.CornerPath) (t : ℝ≥0) (s : Fin 2) : P661.limPath v 1 t s = S07.sidePath v (sideOf s) t := by
  rw [limPath_one]
  fin_cases s <;> rfl

/-- A jump of the limit path is a jump of the corner path before its lifetime. -/
theorem lim_jump {v : S07.CornerPath} (hv : S07.CornerRegular v) {s : Fin 2} {t : ℝ≥0} {a : ℝ} (ht : 0 < t)
    (h : JumpAt (P661.limPath v 1) s t a) (ha : a ≠ 0) : S07.IsJump v (t, sideOf s) ∧ S07.sideJump v (sideOf s) t = a := by
  have hn : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  unfold JumpAt at h
  simp only [lim_coord] at h
  have h1 : S07.sideLeft v (sideOf s) t = S07.sidePath v (sideOf s) t - a := leftLim_eq_of_tendsto h
  have h2 : S07.sideJump v (sideOf s) t = a := by unfold S07.sideJump; rw [h1]; ring
  refine ⟨⟨ht, ?_, by rw [h2]; exact ha⟩, h2⟩
  by_contra hlt
  have hz : ∀ u : ℝ≥0, v.1.toNNReal ≤ u → S07.sidePath v (sideOf s) u = 0 := fun u hu => by
    have : v.2.val u = 0 := hv.2.2.2.2.2.1 u (by rw [← ENNReal.coe_toNNReal hv.2.1.ne]; exact_mod_cast hu)
    unfold S07.sidePath; rw [this]; cases sideOf s <;> rfl
  have hle : v.1.toNNReal ≤ t := not_lt.1 fun h => hlt ((P142.lt_life hv).2 h)
  apply ha
  rcases hle.eq_or_lt with he | hl
  · rw [← h2]
    unfold S07.sideJump
    rw [hz t hle, ← he, P142.sideLeft_life hv, sub_zero]
  · have h3 : Tendsto (fun x => S07.sidePath v (sideOf s) x) (𝓝[<] t) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hl] with u hu using (hz u hu.1.le).symm
    have h4 := tendsto_nhds_unique h h3
    rw [hz t hle] at h4
    linarith

theorem lim_fine {v : S07.CornerPath} (hv : S07.CornerRegular v) (hd : P662.JumpDistinct v.2 v.1) : Fine (P661.limPath v 1) := by
  intro s t a s' t' a' h0 h0' h h' ha he
  have ha' : a' ≠ 0 := by rw [← abs_pos, ← he, abs_pos]; exact ha
  obtain ⟨j1, j2⟩ := lim_jump hv h0 h ha
  obtain ⟨k1, k2⟩ := lim_jump hv h0' h' ha'
  have : ((t, sideOf s) : ℝ≥0 × S07.Side) = (t', sideOf s') := hd j1 k1 (by
    change |S07.sideJump v (sideOf s) t| = |S07.sideJump v (sideOf s') t'|
    rw [j2, k2, he])
  exact ⟨sideOf_inj (congrArg Prod.snd this), congrArg Prod.fst this⟩

/-- Every open set which contains all fine paths has full mass. (The set of fine paths itself need not be Borel.) -/
def OnFine (ν : ProbabilityMeasure S12.SidePath) : Prop :=
  ∀ G : Set S12.SidePath, IsOpen G → (∀ w, Fine w → w ∈ G) → ∀ᵐ w ∂(ν : Measure S12.SidePath), w ∈ G

/-- `P1661.route_converges`: the limit law is carried by fine paths. -/
theorem route_fine {P : ℕ → ℝ} {b : ℕ → SideLengths} {z : ℝ × ℝ} (hs : ConvergingStarts P b z) :
    ∃ ν : ProbabilityMeasure S12.SidePath, Tendsto (fun n => routeLaw (P n) (b n)) atTop (𝓝 ν) ∧
      OnFine ν := by
  obtain ⟨Q, hQ, hW, hV, hae⟩ := P163.path_coupling (P161.E5_1_of P483.recursion) (P162.L5_10e_of P483.recursion)
    P483.corner_law P483.sequences hs
  have hm : ∀ n, Measurable fun x : (ℕ → PeelingSequence) × S07.CornerPath => x.1 n := fun n =>
    (measurable_pi_apply n).comp measurable_fst
  let X : ℕ → (ℕ → PeelingSequence) × S07.CornerPath → S12.SidePath := fun n x => route (P n) (b n) (x.1 n)
  let Z : (ℕ → PeelingSequence) × S07.CornerPath → S12.SidePath := fun x => P661.limPath x.2 1
  have hX : ∀ n, Measurable (X n) := fun n => (measurable_route _ _).comp (hm n)
  have hZ : Measurable Z := P1645.limPath_measurable.comp (measurable_snd.prodMk measurable_const)
  have htr : ∀ n {p : PeelingSequence → Prop}, (∀ᵐ s ∂peelingSequenceLaw (b n), p s) → ∀ᵐ x ∂Q, p (x.1 n) := fun n p hp =>
    ae_of_ae_map (hm n).aemeasurable (by rw [hW n]; exact hp)
  have h1 := ae_all_iff.2 fun n => htr n (P483.sequence_word (b n))
  have h2 := ae_all_iff.2 fun n => htr n (admissible_word (b n))
  have hmeas : TendstoInMeasure Q X atTop Z := by
    intro ε hε
    refine ENNReal.tendsto_nhds_zero.2 fun θ hθ => ?_
    have hθ2 : 0 < θ/2 := ENNReal.half_pos hθ.ne'
    obtain ⟨M, hM⟩ := dips_small hθ2
    let D : ℕ → Set PeelingSequence := fun n =>
      ⋃ m : ℕ, {s | Dip (P n) ((1/2)^(2*(m+M))) ((1/2)^(m+M)) (b n) (S48.stopWord s)}
    have hD : ∀ n, MeasurableSet (D n) := fun n => .iUnion fun m => measurable_dip _ _ _ _
    let B : ℕ → Set ((ℕ → PeelingSequence) × S07.CornerPath) := fun n => (fun x => x.1 n) ⁻¹' D n
    have hB : ∀ n, MeasurableSet (B n) := fun n => hm n (hD n)
    have hBle : ∀ n, Q (B n) ≤ θ/2 := fun n => by
      have e : Q (B n) = peelingSequenceLaw (b n) (D n) := by rw [← hW n, Measure.map_apply (hm n) (hD n)]
      rw [e]
      exact hM _ (by linarith [hs.1 n]) _
    let A : ℕ → Set ((ℕ → PeelingSequence) × S07.CornerPath) := fun n => {x | ε ≤ edist (X n x) (Z x)} \ B n
    have hA : ∀ n, MeasurableSet (A n) := fun n =>
      (measurableSet_le measurable_const ((hX n).edist hZ)).diff (hB n)
    have hAt : Tendsto (fun n => Q (A n)) atTop (𝓝 (Q ∅)) := by
      refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop .empty hA ?_
      filter_upwards [hae, h1, h2] with x hx h1 h2
      obtain ⟨hv, -, hJ, -⟩ := hx
      choose c hc using h2
      obtain ⟨m, hm⟩ := close_edist (Z x) hε
      have hJ' : PreterminalJ1 (fun n => sequencePath (P n) (b n) (S48.asSequence (S48.stopWord (x.1 n)))) x.2 := by
        simp only [h1]; exact hJ
      filter_upwards [close_or_dip hs.1 hs.2.1 hv hc hJ' (δ := (1/2)^(2*(m+M))) (ε := (1/2)^(m+M)) (by positivity) (by positivity)]
        with n hn
      refine iff_of_false ?_ (notMem_empty _)
      rintro ⟨h3, h4⟩
      rcases hn with hn | hn
      · exact h4 (mem_iUnion.2 ⟨m, hn⟩)
      · refine absurd (hm (m+M) (Nat.le_add_right _ _) (X n x) ?_) (not_lt.2 h3)
        have e : X n x = P661.sidesPath (P n) (c n) := by
          simp only [X, route, P967.routePath, hc, Option.getD_some]
        rw [e]; exact hn
    rw [measure_empty] at hAt
    filter_upwards [ENNReal.tendsto_nhds_zero.1 hAt _ hθ2] with n hn
    refine (measure_mono (t := A n ∪ B n) fun x hx => ?_).trans ((measure_union_le _ _).trans
      ((add_le_add hn (hBle n)).trans (ENNReal.add_halves θ).le))
    by_cases h : x ∈ B n
    exacts [.inr h, .inl ⟨hx, h⟩]
  have hd := (hmeas.tendstoInDistribution fun n => (hX n).aemeasurable).tendsto
  refine ⟨_, hd.congr fun n => Subtype.ext ?_, ?_⟩
  · change Q.map (X n) = (peelingSequenceLaw (b n)).map (route (P n) (b n))
    rw [← hW n, Measure.map_map (measurable_route _ _) (hm n)]
    rfl
  · have hz : z ∈ F04.positiveQuadrant := ⟨hs.2.2.1, hs.2.2.2.1⟩
    have h3 : ∀ᵐ v ∂S07.cornerLaw z, S07.CornerRegular v ∧ P662.JumpDistinct v.2 v.1 := by
      filter_upwards [(P149.L5_1_of.2 z hz).2.1, P662.corner_good P149.L5_1_of.1 (P149.L5_1_of.2 z hz).1] with v a b using ⟨a, b.1⟩
    intro G hG hF
    refine (ae_map_iff hZ.aemeasurable hG.measurableSet).2 ?_
    rw [← hV] at h3
    filter_upwards [ae_of_ae_map measurable_snd.aemeasurable h3] with x hx using hF _ (lim_fine hx.1 hx.2)

/-- `P1661.small_converges`: the limit is the zero path. -/
theorem small_fine {P : ℕ → ℝ} {b : ℕ → SideLengths} (hP : ∀ n, 1 < P n)
    (hb : Tendsto (fun n => ((b n).perimeter:ℝ) / P n) atTop (𝓝 0)) :
    ∃ ν : ProbabilityMeasure S12.SidePath, Tendsto (fun n => routeLaw (P n) (b n)) atTop (𝓝 ν) ∧ OnFine ν := by
  let Q : Measure (ℕ → PeelingSequence) := Measure.infinitePi fun n => peelingSequenceLaw (b n)
  have hm : ∀ n, Measurable fun x : ℕ → PeelingSequence => x n := measurable_pi_apply
  have hW : ∀ n, Q.map (fun x => x n) = peelingSequenceLaw (b n) := fun n =>
    Measure.infinitePi_map_eval (fun n => peelingSequenceLaw (b n)) n
  let X : ℕ → (ℕ → PeelingSequence) → S12.SidePath := fun n x => route (P n) (b n) (x n)
  have hX : ∀ n, Measurable (X n) := fun n => (measurable_route _ _).comp (hm n)
  obtain ⟨C, hC, hdip⟩ := dip_mass
  have hmeas : TendstoInMeasure Q X atTop fun _ => zeroPath := by
    intro ε hε
    refine ENNReal.tendsto_nhds_zero.2 fun θ hθ => ?_
    obtain ⟨m, hm'⟩ := close_edist zeroPath hε
    have h1 : Tendsto (fun δ : ℝ => ENNReal.ofReal (C * (δ / (1/2)^m)^2)) (𝓝[>] 0) (𝓝 0) := by
      have h2 : Continuous fun δ : ℝ => ENNReal.ofReal (C * (δ / (1/2)^m)^2) :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      have h3 := (h2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using h3
    obtain ⟨δ, h2, hδ⟩ := ((ENNReal.tendsto_nhds_zero.1 h1 θ hθ).and self_mem_nhdsWithin).exists
    have hδ : 0 < δ := hδ
    filter_upwards [hb.eventually (gt_mem_nhds hδ)] with n hn
    have hP0 : 0 < P n := by linarith [hP n]
    have hbn : ((b n).perimeter:ℝ) ≤ δ * P n := ((div_lt_iff₀ hP0).1 hn).le
    refine le_trans ?_ ((hdip (P n) δ ((1/2)^m) hP0 hδ (by positivity) (b n)).trans h2)
    rw [← hW n, Measure.map_apply (hm n) (measurable_dip _ _ _ _)]
    have h3 : ∀ᵐ x ∂Q, ∀ i, ∃ c, runLengths (b n) ((S48.stopWord (x n)).take i) = some c :=
      ae_of_ae_map (hm n).aemeasurable (by rw [hW n]; exact admissible_word (b n))
    refine measure_mono_ae ?_
    filter_upwards [h3] with x hx hxε
    rcases small_or_dip (hP n) (ε := (1/2)^m) (by positivity) hbn hx with h | h
    · exact h
    · refine absurd (hm' m le_rfl (X n x) ⟨OrderIso.refl _, fun t => ?_, h⟩) (not_lt.2 hxε)
      simp
  have hd := (hmeas.tendstoInDistribution fun n => (hX n).aemeasurable).tendsto
  refine ⟨_, hd.congr fun n => Subtype.ext ?_, fun G hG hF => ?_⟩
  · change Q.map (X n) = (peelingSequenceLaw (b n)).map (route (P n) (b n))
    rw [← hW n, Measure.map_map (measurable_route _ _) (hm n)]
    rfl
  · exact (ae_map_iff measurable_const.aemeasurable hG.measurableSet).2 (.of_forall fun _ => hF _ zero_fine)

/-- `P1661.subsequence_far` with fine limits. -/
theorem subsequence_fine {P : ℕ → ℝ} {b : ℕ → SideLengths} {K : ℝ} {L : ℕ} (hP1 : ∀ n, 1 < P n)
    (hP : Tendsto P atTop atTop) (hK : ∀ n, ((b n).perimeter:ℝ) ≤ K * P n)
    (hL : ∀ n s, (b n).perimeter ≤ L * ((b n).get s + 1)) :
    ∃ ν : ProbabilityMeasure S12.SidePath, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => routeLaw (P (φ n)) (b (φ n))) atTop (𝓝 ν) ∧ OnFine ν := by
  have hP0 : ∀ n, 0 < P n := fun n => by linarith [hP1 n]
  have hmem : ∀ n, (((b n).left:ℝ) / P n, ((b n).right:ℝ) / P n) ∈ Icc (0:ℝ) K ×ˢ Icc (0:ℝ) K := fun n => by
    have h := hK n
    rw [perimeter_eq] at h
    have h1 : (0:ℝ) ≤ (b n).left := by positivity
    have h2 : (0:ℝ) ≤ (b n).right := by positivity
    have := hP0 n
    exact ⟨⟨by positivity, by rw [div_le_iff₀ this]; linarith⟩, ⟨by positivity, by rw [div_le_iff₀ this]; linarith⟩⟩
  obtain ⟨⟨x, y⟩, hxy, φ, hφ, hlim⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hmem
  have hPφ := hP.comp hφ.tendsto_atTop
  have hx : Tendsto (fun n => ((b (φ n)).left:ℝ) / P (φ n)) atTop (𝓝 x) := (continuous_fst.tendsto _).comp hlim
  have hy : Tendsto (fun n => ((b (φ n)).right:ℝ) / P (φ n)) atTop (𝓝 y) := (continuous_snd.tendsto _).comp hlim
  have h0 : ∀ a : ℝ, Tendsto (fun n => a / P (φ n)) atTop (𝓝 0) := fun a => hPφ.const_div_atTop a
  have hp : Tendsto (fun n => ((b (φ n)).perimeter:ℝ) / P (φ n)) atTop (𝓝 (x+y)) := by
    have h := (hx.add hy).add (h0 2)
    rw [add_zero] at h
    refine h.congr fun n => ?_
    rw [perimeter_eq]; ring
  have side : ∀ (s : Side) (u : ℝ), Tendsto (fun n => ((b (φ n)).get s:ℝ) / P (φ n)) atTop (𝓝 u) → x + y ≤ L * u := by
    intro s u hu
    have h := (hu.add (h0 1)).const_mul (L:ℝ)
    rw [add_zero] at h
    refine le_of_tendsto_of_tendsto' hp h fun n => ?_
    have h1 : ((b (φ n)).perimeter:ℝ) ≤ L * ((b (φ n)).get s + 1) := by exact_mod_cast hL (φ n) s
    rw [← add_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h1 (hP0 _).le
  have sx := side .left x hx
  have sy := side .right y hy
  have x0 : 0 ≤ x := hxy.1.1
  have y0 : 0 ≤ y := hxy.2.1
  by_cases h : 0 < x ∧ 0 < y
  · obtain ⟨ν, hν⟩ := route_fine (P := P ∘ φ) (b := b ∘ φ) (z := (x,y))
      ⟨fun n => hP1 _, hPφ, h.1, h.2, hx, hy⟩
    exact ⟨ν, φ, hφ, hν⟩
  · have e : x + y = 0 := by
      rcases not_and_or.1 h with h | h
      · have : x = 0 := le_antisymm (not_lt.1 h) x0
        rw [this, mul_zero] at sx; linarith
      · have : y = 0 := le_antisymm (not_lt.1 h) y0
        rw [this, mul_zero] at sy; linarith
    rw [e] at hp
    obtain ⟨ν, hν⟩ := small_fine (P := P ∘ φ) (b := b ∘ φ) (fun n => hP1 _) hp
    exact ⟨ν, φ, hφ, hν⟩

end CriticalFK.P1881
