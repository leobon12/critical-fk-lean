import CriticalFK.P2220Step
import CriticalFK.P2078Steps
import CriticalFK.P1644Window

/-! P2220, part 2: when can the side come down to the level E - c between the birth of the ring and the end of the window? Only for c = 0 and only at the end, and then the end is no jump (`spot`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2220
open I01 S08 P1153 P1374 P1644 P143

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {a : S12.Address} {v : S12.PrimaryNode}

/-- A jump does not start from a level which the side has not passed before. -/
theorem no_touch (hF : Fine (side (path v), life v)) {k : Fin 2} {σ θ : ℝ≥0} {D : ℝ} (hσ : σ < θ) (hθ : (θ : ℝ≥0∞) < life v) (h0 : G (path v) θ ≠ 0)
    (hl : Function.leftLim (sw v k) θ = D) (hup : ∀ u, σ ≤ u → u < θ → D < sw v k u) : False := by
  obtain ⟨i, hi⟩ := jump_some h0
  have hb : BackAt (sw v k) θ D := ⟨σ, hσ, fun r hr => (hup r hr.1.le hr.2).le⟩
  by_cases hik : i = k
  · subst hik
    refine hF θ θ 0 hθ ⟨i, i + 1, by fin_cases i <;> decide, .inr (.inr (.inl ⟨hi, .inr ?_⟩))⟩
    change BackAt (sw v i) θ (Function.leftLim (sw v i) θ)
    rw [hl]; exact hb
  · exact hF θ θ 0 hθ ⟨i, k, hik, .inr (.inr (.inr (.inl ⟨hi, D, .inr hl, .inl hb⟩)))⟩

theorem spot (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) (hF : Fine (side (path v), life v)) {k : Fin 2} {σ t : ℝ≥0} (hσt : σ < t) (ht : (t : ℝ≥0∞) < life v)
    {I h : ℕ → ℕ} (h0 : G (path v) σ ≠ 0) (hI : At p ω a v I σ) (hh : P1823.Stop p ω a v 0 h t) {E c : ℝ} (hE : Tendsto (sw v k) (𝓝[<] t) (𝓝 E)) (hc : 0 ≤ c)
    (hup : ∀ u, σ ≤ u → u < t → E - c < sw v k u) {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop) {l H : ℕ → ℕ} (h1 : ∀ᶠ j in U, I j < l j) (h2 : ∀ᶠ j in U, l j ≤ h j)
    (hH : Tendsto (fun j => (H j : ℝ) / p.scale j) atTop (𝓝 (E - c))) (h3 : ∀ᶠ j in U, len p ω a j (l j) k ≤ H j) :
    c = 0 ∧ G (path v) t = 0 ∧ Tendsto (fun j => (l j : ℝ) / T p j) U (𝓝 t) := by
  have hT := (T_atTop g.scale).eventually_gt_atTop 0
  have hP := g.scale.eventually_gt_atTop 0
  have tI := at_tendsto g hv hI
  have b1 : ∀ᶠ j in U, (I j : ℝ) / T p j ≤ (l j : ℝ) / T p j := by
    filter_upwards [h1, hU hT] with j q1 q2 using div_le_div_of_nonneg_right (by exact_mod_cast q1.le) q2.le
  have b2 : ∀ᶠ j in U, (l j : ℝ) / T p j ≤ (h j : ℝ) / T p j := by
    filter_upwards [h2, hU hT] with j q1 q2 using div_le_div_of_nonneg_right (by exact_mod_cast q1) q2.le
  obtain ⟨θ', -, hθ'⟩ : ∃ θ' ∈ Icc (0:ℝ) (t + 1), Tendsto (fun j => (l j : ℝ) / T p j) U (𝓝 θ') := by
    have : ∀ᶠ j in U, (l j : ℝ) / T p j ∈ Icc (0:ℝ) (t + 1) := by
      filter_upwards [b2, hU hT, hU (hh.1.eventually_lt_const (show (t:ℝ) < t + 1 by linarith))] with j q1 q2 q3
      exact ⟨by positivity, q1.trans q3.le⟩
    exact isCompact_Icc.ultrafilter_le_nhds' (U.map fun j => (l j : ℝ) / T p j) this
  have c1 := le_of_tendsto_of_tendsto (tI.mono_left hU) hθ' b1
  have c2 := le_of_tendsto_of_tendsto hθ' (hh.1.mono_left hU) b2
  lift θ' to ℝ≥0 using σ.coe_nonneg.trans c1 with θ
  have hx : σ ≤ θ := NNReal.coe_le_coe.1 c1
  have hy : θ ≤ t := NNReal.coe_le_coe.1 c2
  have hθ : (θ : ℝ≥0∞) < life v := (ENNReal.coe_le_coe.2 hy).trans_lt ht
  have low : ∀ {w : ℝ}, Tendsto (fun j => (len p ω a j (l j) k : ℝ) / p.scale j) U (𝓝 w) → w ≤ E - c := fun hw =>
    le_of_tendsto_of_tendsto hw (hH.mono_left hU) (by filter_upwards [h3, hU hP] with j q1 q2 using div_le_div_of_nonneg_right (by exact_mod_cast q1) q2.le)
  have hlE : Function.leftLim (sw v k) t = E := by
    have := leftNeBot (zero_le.trans_lt hσt)
    exact leftLim_eq_of_tendsto hE
  rcases hx.eq_or_lt with rfl | hx
  · -- just after the birth
    have h4 := low (lim_after g hv hθ h0 hI hU hθ' h1 k)
    exact absurd (hup _ le_rfl hσt) (not_lt.2 h4)
  have hnb := leftNeBot (zero_le.trans_lt hx)
  have before : ∀ {I'}, G (path v) θ ≠ 0 → At p ω a v I' θ → (∀ᶠ j in U, l j ≤ I' j) → False := fun h5 hI' h6 => by
    have h7 := low (lim_before g hv hθ h5 hI' hU hθ' h6 k)
    refine no_touch hF hx hθ h5 (D := E - c) (le_antisymm h7 ?_) fun u u1 u2 => hup u u1 (u2.trans_le hy)
    refine ge_of_tendsto ((side (path v) k).property.tendsto_nhdsLT_leftLim θ) ?_
    filter_upwards [Ioo_mem_nhdsLT hx] with u hu using (hup u hu.1.le (hu.2.trans_le hy)).le
  rcases hy.lt_or_eq with hy | rfl
  · exfalso
    by_cases h5 : G (path v) θ = 0
    · exact absurd (hup θ hx.le hy) (not_lt.2 (low (lim_flat g hv hF hθ h5 hU hθ' k)))
    · obtain ⟨I', hI'⟩ := jump_at g hv hθ h5
      rcases Ultrafilter.eventually_or.1 (Eventually.of_forall (f := (U : Filter ℕ)) fun j => le_or_gt (l j) (I' j)) with h6 | h6
      · exact before h5 hI' h6
      · exact absurd (hup θ hx.le hy) (not_lt.2 (low (lim_after g hv hθ h5 hI' hU hθ' h6 k)))
  · by_cases h5 : G (path v) θ = 0
    · have h6 := low (lim_flat g hv hF hθ h5 hU hθ' k)
      rw [← flat hF hθ h5 k, hlE] at h6
      exact ⟨by linarith, h5, hθ'⟩
    · obtain ⟨I', hI', h6⟩ := hh.2 h5
      exact (before h5 hI' (by filter_upwards [h2, hU h6] with j q1 q2; omega)).elim

/-- The length of the side at the end of the window. -/
theorem end_len (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) (hF : Fine (side (path v), life v)) {k : Fin 2} {t : ℝ≥0} (h0 : 0 < t) (ht : (t : ℝ≥0∞) < life v)
    {h : ℕ → ℕ} (hh : P1823.Stop p ω a v 0 h t) {E : ℝ} (hE : Tendsto (sw v k) (𝓝[<] t) (𝓝 E)) :
    Tendsto (fun j => (len p ω a j (h j) k : ℝ) / p.scale j) atTop (𝓝 E) := by
  have hlE : Function.leftLim (sw v k) t = E := by
    have := leftNeBot h0
    exact leftLim_eq_of_tendsto hE
  by_cases h5 : G (path v) t = 0
  · have := lim_flat g hv hF ht h5 le_rfl hh.1 k
    rwa [← flat hF ht h5 k, hlE] at this
  · obtain ⟨I', hI', h6⟩ := hh.2 h5
    have := lim_before g hv ht h5 hI' le_rfl hh.1 (h6.mono fun j h => by omega) k
    rwa [hlE] at this

/-- The states at the end of the window are there. -/
theorem state_ev (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < life v) {h : ℕ → ℕ} (hh : Tendsto (fun j => (h j : ℝ) / T p j) atTop (𝓝 (t : ℝ))) :
    ∀ᶠ j in atTop, ∃ z e, requestState (p.finite j ω) a (h j) = some z ∧ (requestTrace (p.finite j ω) a)[h j]? = some e := by
  have hlt : (t : ℝ) < (life v).toReal := (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top (g.life a v hv)).2 ht
  filter_upwards [lt_ev g tendsto_id hh (node_parts g.scale hv (g.node a) (g.life a v hv)).2.1 hlt] with j hj
  have hj : h j < (requestTrace (p.finite j ω) a).length := hj
  obtain ⟨z, hz⟩ := P1798.state_ex (List.getElem?_eq_getElem hj)
  exact ⟨z, _, hz, List.getElem?_eq_getElem hj⟩

end CriticalFK.P2220
