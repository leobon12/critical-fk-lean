import CriticalFK.P939Rigid

/-! P939, 4: injective maps of the rings `r j < |u| < 1` into the punctured disk which keep the circle and 1 tend to the identity,
uniformly up to the circle, when `r j → 0`. -/

set_option autoImplicit false
noncomputable section
open Set Metric Filter Topology IGBlueprint
namespace CriticalFK.P939
open CriticalFK.S49 CriticalFK.P615
open MoT.Pf.S24_L2 (refl)
open scoped ComplexConjugate

/-- Growing rings around the circle. -/
def wide (m : ℕ) : Set ℂ := {u | 1 / ((m : ℝ) + 3) < ‖u‖ ∧ ‖u‖ < 3 / 2}

theorem wide_open (m : ℕ) : IsOpen (wide m) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem third_le (m : ℕ) : 0 < 1 / ((m : ℝ) + 3) ∧ 1 / ((m : ℝ) + 3) ≤ 1 / 3 :=
  ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith [m.cast_nonneg (α := ℝ)])⟩

theorem mem_wide {δ : ℝ} (h : 0 < δ) : ∃ m, ∀ u : ℂ, δ ≤ ‖u‖ → ‖u‖ ≤ 1 → u ∈ wide m := by
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt h
  refine ⟨m, fun u h1 h2 => ⟨lt_of_le_of_lt ?_ (hm.trans_le h1), by linarith⟩⟩
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem refl_in {h : ℂ → ℂ} {z : ℂ} (hz : ‖z‖ ≤ 1) : refl h z = h z := ite_eq_left hz

/-- The reflected map is holomorphic across the circle. -/
theorem refl_diff {r : ℝ} {P : ℂ → ℂ} (h : Edge r P) {m : ℕ} (h1 : r < 1 / ((m : ℝ) + 3)) (h2 : r < 1 / 4) :
    DifferentiableOn ℂ (refl P) (wide m) := by
  intro z hz
  refine DifferentiableAt.differentiableWithinAt ?_
  rcases lt_or_ge ‖z‖ 1 with hlt | hge
  · have hr : ring r ∈ 𝓝 z := (isOpen_ring r).mem_nhds ⟨h1.trans hz.1, hlt⟩
    refine (h.hol.differentiableAt hr).congr_of_eventuallyEq ?_
    filter_upwards [hr] with w hw using refl_in hw.2.le
  · have z0 : 0 < ‖z‖ := one_pos.trans_le hge
    set x : ℂ := z / (‖z‖ : ℂ) with hx
    have hx1 : ‖x‖ = 1 := by rw [hx, norm_div, Complex.norm_real, norm_norm, div_self z0.ne']
    have hd : dist z x < 3 / 4 := by
      have e : z - x = ((‖z‖ - 1 : ℝ) : ℂ) * x := by
        have : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast z0.ne'
        rw [hx]; push_cast; field_simp
      rw [dist_eq_norm, e, norm_mul, hx1, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith [hz.2]
    have hfar : ∀ w ∈ ball x (3 / 4), r < ‖w‖ := fun w hw => by
      have h3 := norm_sub_norm_le x w
      rw [mem_ball, dist_comm, dist_eq_norm] at hw
      rw [hx1] at h3
      linarith
    have hin : ∀ w ∈ closedBall (0 : ℂ) 1 ∩ ball x (3 / 4), w ∈ ring r ∪ S04.boundaryCircle := fun w hw =>
      (mem_edge h.rad.2).2 ⟨hfar w hw.2, by simpa using hw.1⟩
    exact (MoT.Pf.S24_L2.differentiableOn_refl hx1 (h.hol.mono fun w hw => ⟨hfar w hw.2, by simpa using hw.1⟩) (h.cont.mono hin)
      (fun w _ e => h.on_circle e) fun w hw => h.ne_zero (hin w hw)).differentiableAt (isOpen_ball.mem_nhds hd)

theorem refl_bound {r c : ℝ} {P : ℂ → ℂ} (h : Edge r P) {m : ℕ} (h1 : r < 1 / ((m : ℝ) + 3)) (c0 : 0 < c) (c1 : c ≤ 1)
    (hc : ∀ u ∈ cring (1 / 2), c ≤ ‖P u‖) : ∀ z ∈ wide m, ‖refl P z‖ ≤ c⁻¹ := by
  intro z hz
  rcases le_or_gt ‖z‖ 1 with hle | hgt
  · rw [refl_in hle]
    exact (h.norm_le ((mem_edge h.rad.2).2 ⟨h1.trans hz.1, hle⟩)).trans ((one_le_inv₀ c0).2 c1)
  · have e : refl P z = (conj (P (conj z)⁻¹))⁻¹ := ite_eq_right (not_le.2 hgt)
    rw [e, norm_inv, Complex.norm_conj]
    refine inv_anti₀ c0 (hc _ ?_)
    have z0 : 0 < ‖z‖ := one_pos.trans hgt
    refine ⟨?_, ?_⟩ <;> rw [norm_inv, Complex.norm_conj]
    · rw [le_inv_comm₀ (by norm_num) z0]; linarith [hz.2]
    · exact (inv_lt_one_of_one_lt₀ hgt).le

/-- Along a subsequence. -/
theorem sub_id {r : ℕ → ℝ} {P : ℕ → ℂ → ℂ} (hE : ∀ j, Edge (r j) (P j)) (hr : Tendsto r atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ δ > 0, ∀ ε > 0, ∀ᶠ k in atTop, ∀ u ∈ cring δ, ‖P (φ k) u - u‖ < ε := by
  obtain ⟨c, c0, c1, hc⟩ := low hE hr
  have hsm : ∀ m : ℕ, ∀ᶠ j in atTop, r j < 1 / ((m : ℝ) + 3) := fun m => hr.eventually (gt_mem_nhds (third_le m).1)
  have h4 : ∀ᶠ j in atTop, r j < 1 / 4 := hr.eventually (gt_mem_nhds (by norm_num))
  have hD : ∀ m, ∀ᶠ j in atTop, DifferentiableOn ℂ (refl (P j)) (wide m) := fun m => by
    filter_upwards [hsm m, h4] with j h1 h2 using refl_diff (hE j) h1 h2
  obtain ⟨φ, f, hφ, hf⟩ := montel_exhaust wide_open hD (fun m => ⟨c⁻¹, by
    filter_upwards [hsm m, hc] with j h1 h2 using refl_bound (hE j) h1 c0 c1 h2⟩)
  have hφt := hφ.tendsto_atTop
  have hfd : ∀ m, DifferentiableOn ℂ f (wide m) := fun m => (hf m).differentiableOn (hφt.eventually (hD m)) (wide_open m)
  have hpt : ∀ u : ℂ, 0 < ‖u‖ → ‖u‖ ≤ 1 → Tendsto (fun k => P (φ k) u) atTop (𝓝 (f u)) ∧ ContinuousAt f u ∧ DifferentiableAt ℂ f u :=
    fun u h0 h1 => by
    obtain ⟨m, hm⟩ := mem_wide h0
    have hu := hm u le_rfl h1
    have hd := (hfd m).differentiableAt ((wide_open m).mem_nhds hu)
    exact ⟨((hf m).tendsto_at hu).congr fun k => refl_in h1, hd.continuousAt, hd⟩
  have hcirc : ∀ u : ℂ, ‖u‖ = 1 → ‖f u‖ = 1 := fun u hu =>
    tendsto_nhds_unique (hpt u (hu ▸ one_pos) hu.le).1.norm (by simp only [(hE _).on_circle hu]; exact tendsto_const_nhds)
  have hf1 : f 1 = 1 := tendsto_nhds_unique (hpt 1 (by simp) (by simp)).1 (by simp only [(hE _).root]; exact tendsto_const_nhds)
  -- the rings
  let R : ℕ → Set ℂ := fun m => ring (1 / ((m : ℝ) + 3))
  have hRW : ∀ m, R m ⊆ wide m := fun m z hz => ⟨hz.1, by linarith [hz.2]⟩
  have hR0 : ∀ m, R m ⊆ ring 0 := fun m z hz => ⟨(third_le m).1.trans hz.1, hz.2⟩
  have hRc : ∀ m, IsPreconnected (R m) := fun m =>
    (ring_connected (third_le m).1.le ((third_le m).2.trans_lt (by norm_num))).isPreconnected
  have hRE : ∀ m, ∀ᶠ k in atTop, DifferentiableOn ℂ (P (φ k)) (R m) ∧ InjOn (P (φ k)) (R m) ∧ ∀ z ∈ R m, P (φ k) z ≠ 0 := fun m => by
    filter_upwards [hφt.eventually (hsm m)] with k hk
    have hs : R m ⊆ ring (r (φ k)) := fun z hz => ⟨hk.trans hz.1, hz.2⟩
    exact ⟨(hE _).hol.mono hs, (hE _).inj.mono (hs.trans subset_union_left), fun z hz => (hE _).ne_zero (Or.inl (hs hz))⟩
  have hl : ∀ m, TendstoLocallyUniformlyOn (fun k => P (φ k)) f atTop (R m) := fun m =>
    ((hf m).mono (hRW m)).congr fun k z hz => refl_in hz.2.le
  have hmemR : ∀ z ∈ ring 0, ∃ m, z ∈ R m := fun z hz => by
    obtain ⟨m, hm⟩ := mem_wide hz.1
    exact ⟨m, (hm z le_rfl hz.2.le).1, hz.2⟩
  -- the limit is not constant
  have hhalf : ∀ m, sphere (0 : ℂ) (1 / 2) ⊆ R m := fun m z hz => by
    have h1 : ‖z‖ = 1 / 2 := by simpa using hz
    exact ⟨by rw [h1]; exact (third_le m).2.trans_lt (by norm_num), by rw [h1]; norm_num⟩
  have hnc : ∀ m, ¬ ∃ κ, EqOn f (fun _ => κ) (R m) := by
    rintro m ⟨κ, hκ⟩
    have hκ1 : κ = 1 := by
      have h1 : Tendsto (fun s : ℝ => f (s : ℂ)) (𝓝[<] 1) (𝓝 (f 1)) :=
        (hpt 1 (by simp) (by simp)).2.1.tendsto.comp ((Complex.continuous_ofReal.tendsto' 1 1 (by simp)).mono_left nhdsWithin_le_nhds)
      have h2 : Tendsto (fun s : ℝ => f (s : ℂ)) (𝓝[<] 1) (𝓝 κ) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with s hs
        have hn : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hs.1])]
        exact (hκ ⟨by rw [hn]; linarith [hs.1, (third_le m).2], by rw [hn]; exact hs.2⟩).symm
      exact (tendsto_nhds_unique h2 h1).trans hf1
    have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_ring _)).1 (hl m) _ (hhalf m) (isCompact_sphere _ _)
    obtain ⟨k, hk, hk3, hk4⟩ := ((Metric.tendstoUniformlyOn_iff.1 hu (1 / 4) (by norm_num)).and
      ((hφt.eventually h4).and (hRE m))).exists
    have hV : Convex ℝ (ball (0 : ℂ) 1 ∩ {v : ℂ | v.re < 3 / 4}) :=
      (convex_ball _ _).inter (convex_halfSpace_re_lt _)
    have hcov := (hE (φ k)).cover (t := 1 / 2) (by linarith) hV.isPreconnected (fun v hv => by simpa using hv.1) (fun u hu' hv => by
      have hu2 : u ∈ sphere (0 : ℂ) (1 / 2) := by simpa using hu'
      have h1 := hk u hu2
      rw [show f u = 1 from (hκ (hhalf m hu2)).trans hκ1, dist_eq_norm] at h1
      have h2 := (Complex.re_le_norm (1 - P (φ k) u)).trans_lt h1
      have h3 : (P (φ k) u).re < 3 / 4 := hv.2
      rw [Complex.sub_re, Complex.one_re] at h2
      linarith) (by
      obtain ⟨z, hz, hd⟩ := (hE (φ k)).near (t := 1 / 2) (by linarith) (by norm_num) (ξ := -1) (by simp) one_pos
      refine ⟨z, hz, by simpa using ((hE (φ k)).maps ⟨by linarith [hz.1], hz.2⟩).2, ?_⟩
      rw [dist_eq_norm] at hd
      have h2 := (Complex.re_le_norm (P (φ k) z - -1)).trans_lt hd
      rw [Complex.sub_re, Complex.neg_re, Complex.one_re] at h2
      show (P (φ k) z).re < 3 / 4
      linarith)
    obtain ⟨z, hz, h0⟩ := hcov (show (0 : ℂ) ∈ ball (0 : ℂ) 1 ∩ {v : ℂ | v.re < 3 / 4} from
      ⟨by simp, by show (0 : ℂ).re < 3 / 4; norm_num⟩)
    exact (hE (φ k)).ne_zero (Or.inl ⟨by linarith [hz.1], hz.2⟩) h0
  -- so it is the identity
  have hinj : InjOn f (ring 0) := by
    intro a ha b hb he
    obtain ⟨m, hm⟩ := mem_wide (lt_min ha.1 hb.1)
    exact inj_lim (isOpen_ring _) (hRc m) ((hRE m).mono fun k hk => ⟨hk.1, hk.2.1⟩) (hl m) (hnc m)
      ⟨(hm a (min_le_left _ _) ha.2.le).1, ha.2⟩ ⟨(hm b (min_le_right _ _) hb.2.le).1, hb.2⟩ he
  have hdf : DifferentiableOn ℂ f (ring 0) := fun z hz => (hpt z hz.1 hz.2.le).2.2.differentiableWithinAt
  have hle : ∀ z ∈ ring 0, ‖f z‖ ≤ 1 := fun z hz => by
    refine le_of_tendsto (hpt z hz.1 hz.2.le).1.norm ?_
    filter_upwards [hφt.eventually (hr.eventually (gt_mem_nhds hz.1))] with k hk
    exact (hE _).norm_le (Or.inl ⟨hk, hz.2⟩)
  have hmaps : MapsTo f (ring 0) (ring 0) := fun z hz => by
    obtain ⟨m, hm⟩ := hmemR z hz
    refine ⟨norm_pos_iff.2 (no_zero (isOpen_ring _) (hRc m) ((hRE m).mono fun k hk => ⟨hk.1, hk.2.2⟩) (hl m) (hnc m) hm),
      lt_of_le_of_ne (hle z hz) fun h1 => hnc m ⟨f z, ?_⟩⟩
    exact Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (hRc m) (isOpen_ring _) (hdf.mono (hR0 m)) hm
      fun w hw => (hle w (hR0 m hw)).trans h1.ge
  have hcont : ContinuousOn f (ring 0 ∪ S04.boundaryCircle) := fun z hz => by
    have := (mem_edge one_pos).1 hz
    exact (hpt z this.1 this.2).2.1.continuousWithinAt
  obtain ⟨a, ha⟩ := rigid hdf hinj hmaps (out_of_edge one_pos hcont (fun z hz => hcirc z hz) hmaps)
  have hsc : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ ≤ 1 → f z = a * z := fun z h0 h1 => by
    have hg : Tendsto (fun s : ℝ => (s : ℂ) * z) (𝓝[<] 1) (𝓝 z) := by
      have : Continuous fun s : ℝ => (s : ℂ) * z := by fun_prop
      exact (this.tendsto' 1 z (by simp)).mono_left nhdsWithin_le_nhds
    have h2 := (hpt z h0 h1).2.1.tendsto.comp hg
    have h3 : Tendsto (fun s : ℝ => a * ((s : ℂ) * z)) (𝓝[<] 1) (𝓝 (a * z)) := hg.const_mul a
    refine tendsto_nhds_unique (h2.congr' ?_) h3
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs
    have hn : ‖(s : ℂ) * z‖ = s * ‖z‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1.le]
    exact ha _ ⟨by rw [hn]; exact mul_pos hs.1 h0, by rw [hn]; nlinarith [hs.1, hs.2]⟩
  have ha1 : a = 1 := by have := hsc 1 (by simp) (by simp); rw [hf1, mul_one] at this; exact this.symm
  refine ⟨φ, hφ, fun δ hδ ε hε => ?_⟩
  obtain ⟨m, hm⟩ := mem_wide hδ
  have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact (wide_open m)).1 (hf m) (cring δ)
    (fun u hu => hm u hu.1 hu.2) (isCompact_cring δ)
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu ε hε] with k hk u hu
  have := hk u hu
  rwa [refl_in hu.2, hsc u (hδ.trans_le hu.1) hu.2, ha1, one_mul, dist_comm, dist_eq_norm] at this

theorem tends_compact {r : ℕ → ℝ} {P : ℕ → ℂ → ℂ} (hE : ∀ j, Edge (r j) (P j)) (hr : Tendsto r atTop (𝓝 0)) {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) : ∀ᶠ j in atTop, ∀ u ∈ cring δ, ‖P j u - u‖ < ε := by
  by_contra hcon
  obtain ⟨φ, hφ, hb⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
  obtain ⟨ψ, -, h⟩ := sub_id (fun j => hE (φ j)) (hr.comp hφ.tendsto_atTop)
  obtain ⟨k, hk⟩ := (h δ hδ ε hε).exists
  exact hb (ψ k) hk

/-- **The maps tend to the identity, uniformly on their whole domains.** -/
theorem tends_id {r : ℕ → ℝ} {P : ℕ → ℂ → ℂ} (hE : ∀ j, Edge (r j) (P j)) (hr : Tendsto r atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ u ∈ ring (r j) ∪ S04.boundaryCircle, ‖P j u - u‖ < ε := by
  set δ := min (ε / 4) (1 / 2) with hδ
  have δ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have δ1 : δ ≤ 1 / 2 := min_le_right _ _
  have δ2 : δ ≤ ε / 4 := min_le_left _ _
  filter_upwards [tends_compact hE hr δ0 δ0, hr.eventually (gt_mem_nhds δ0)] with j h1 h2 u hu
  have hu' := (mem_edge (hE j).rad.2).1 hu
  rcases le_or_gt δ ‖u‖ with h | h
  · exact (h1 u ⟨h, hu'.2⟩).trans_le (by linarith)
  have hP : ‖P j u‖ ≤ 2 * δ := by
    rcases (by linarith : 2 * δ ≤ 1).eq_or_lt with e | e
    · rw [e]; exact (hE j).norm_le hu
    by_contra hcon
    obtain ⟨w, hw, he⟩ := (hE j).cover_ring h2 (by linarith) (by linarith) e (fun v hv => by
      have h3 := h1 v ⟨hv.ge, by rw [hv]; linarith⟩
      have h4 := norm_sub_norm_le (P j v) v
      linarith) (⟨not_le.1 hcon, ((hE j).maps ⟨hu'.1, by linarith⟩).2⟩ : P j u ∈ ring (2 * δ))
    have := (hE j).inj (Or.inl ⟨h2.trans hw.1, hw.2⟩) hu he
    rw [this] at hw
    exact absurd hw.1 (not_lt.2 h.le)
  calc ‖P j u - u‖ ≤ ‖P j u‖ + ‖u‖ := norm_sub_le _ _
    _ < ε := by linarith

end CriticalFK.P939
