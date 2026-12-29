import CriticalFK.P435StateB
import CriticalFK.P435View
import CriticalFK.P432Line

/-! P435, second cut, part 20: beads whose readings are all defined, the bead of weight 3 whose opening was moved, its canonical chart. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open MoT.S05M5 (Occ ob)
open CriticalFK.S41 (len bank lenM pointAt moveStart medianRadius canon state D2 D3 sideLens)
open CriticalFK.P291 (Nice Inv cr cr_off)
open CriticalFK.P432 (Fl cl flat_all af af_edge af_mul af_add)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P435

variable {h g : HField}

/-- All readings are defined. -/
structure Bd (h : HField) : Prop where
  nice : Nice h
  fin : ∀ s, len 2 s h < ⊤
  area : Af h

theorem Bd.ry (B : Bd h) (s : Side) : Ry s h := (ry_of_nice B.nice (B.fin s)).1
theorem Bd.et (B : Bd h) (s : Side) : et s h = len 2 s h := by
  unfold P435.et; rw [(ry_of_nice B.nice (B.fin s)).2, P291.len_bank]

theorem Bd.pos (B : Bd h) (s : Side) : 0 < len 2 s h := by
  have := P291.bank_full B.nice s isOpen_Ioi ⟨1, show (0 : ℝ) < 1 from one_pos⟩ subset_rfl
  rw [P291.len_bank]; exact this.trans_le (measure_mono (subset_univ _))

theorem Af.at_ne (A : Af h) : at' h ≠ 0 := by
  have h1 : 0 < S01.criticalChaos h (points hWin) := A.good.2.1.2.2 _ hWin.isOpen Subset.rfl ⟨Complex.I, show 0 < Complex.I.im by simp⟩
  unfold at'; rw [ar_eq A]
  exact (h1.trans_le (measure_mono (subset_univ _))).ne'

theorem Bd.mass (B : Bd h) : P282.Mass 2 h := P282.mass_of le_rfl (B.pos .left) (B.fin .left) (B.fin .right)

/-! ## One set for all beads -/

theorem fine_inv (W : ℝ) (hW : ∀ᵐ h ∂S41.beadLaw 2 W, S01.criticalChaos h univ < ⊤) : ∃ G : Set HField, Inv G ∧ (∀ᵐ h ∂S41.beadLaw 2 W, h ∈ G) ∧ ∀ h ∈ G, Af h := by
  obtain ⟨G, g1, g2, g3, g4, g5⟩ := P291.exists_fine W
  have m : Measurable fun h : HField => S01.criticalChaos h univ := (Measure.measurable_coe MeasurableSet.univ).comp (P47.measurable_criticalChaos hWin)
  have k1 : ∀ a : ℝ, 0 < a → ∀ h, Af h → Af (chg 2 hWin (mulChart a) h) := fun a ha h A => A.dil ha
  refine ⟨G ∩ {h | S01.criticalChaos h univ < ⊤}, ⟨g1.inter (measurableSet_lt m measurable_const), fun h hh => (g2 h hh.1).nice, fun a ha h => ?_, fun c h => ?_⟩,
    g3.and hW, fun h hh => ⟨(g2 h hh.1).ag, hh.2⟩⟩
  · constructor
    · rintro ⟨h1, h2⟩
      have h3 := (g4 a ha h).1 h1
      have h4 := k1 a⁻¹ (inv_pos.2 ha) _ ⟨(g2 _ h1).ag, h2⟩
      have e : chg 2 hWin (mulChart ((a⁻¹ : ℝ) : ℂ)) (chg 2 hWin (mulChart (a : ℂ)) h) = h := P291.dil_inv ha h
      rw [e] at h4
      exact ⟨h3, h4.fin⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(g4 a ha h).2 h1, (k1 a ha h ⟨(g2 h h1).ag, h2⟩).fin⟩
  · have key : h ∈ G → (S01.criticalChaos (IGBlueprint.shift h c) univ < ⊤ ↔ S01.criticalChaos h univ < ⊤) := fun hh => by
      rw [P291.chaos_shift (g2 h hh).ag]
      have h0 : ENNReal.ofReal (Real.exp (2 * c)) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
      refine ⟨fun h1 => lt_top_iff_ne_top.2 fun e => ?_, fun h1 => ENNReal.mul_lt_top ENNReal.ofReal_lt_top h1⟩
      rw [e, ENNReal.mul_top h0] at h1; exact lt_irrefl _ h1
    show (IGBlueprint.shift h c ∈ G ∧ _) ↔ (h ∈ G ∧ _)
    rw [g5]
    exact and_congr_right fun hh => key hh

/-- **One set of beads** for the weights 2 and 3. -/
theorem exists_bd : ∃ G : Set HField, Inv G ∧ (∀ᵐ h ∂D2, h ∈ G) ∧ (∀ᵐ h ∂D3, h ∈ G) ∧ ∀ h ∈ G, Bd h := by
  obtain ⟨G, hG, h2⟩ := P432.exists_set
  obtain ⟨A, a1, a2, a3⟩ := fine_inv 2 (P291.area_fin.mono fun h hh => by rw [P291.area_two] at hh; exact hh.2)
  obtain ⟨B, b1, b2, b3⟩ := fine_inv 3 (P434.area_three.mono fun h hh => by rw [P291.area_two] at hh; exact hh.2)
  refine ⟨G ∩ (A ∪ B), ⟨hG.inv.meas.inter (a1.meas.union b1.meas), fun h hh => hG.inv.nice h hh.1, fun a ha h => ?_, fun c h => ?_⟩,
    ?_, ?_, fun h hh => ⟨hG.inv.nice h hh.1, hG.fin h hh.1, hh.2.elim (a3 h) (b3 h)⟩⟩
  · exact and_congr (hG.inv.dil a ha h) (or_congr (a1.dil a ha h) (b1.dil a ha h))
  · exact and_congr (hG.inv.shift c h) (or_congr (a1.shift c h) (b1.shift c h))
  · filter_upwards [h2, a2] with h k1 k2 using ⟨k1, Or.inl k2⟩
  · filter_upwards [hG.three, b2] with h k1 k2 using ⟨k1, Or.inr k2⟩

/-! ## The moved opening -/

theorem cl_eq (H : Fl h) : cl h = cr h := by
  have k := (P291.cg_chart flat_all H.cg (af_edge one_pos 0 (I := {0}ᶜ) (J := univ) isOpen_compl_singleton fun _ _ => mem_univ _)).2
  have e : (fun x : ℝ => 1 * x + 0) = id := funext fun x => by simp
  rw [af_mul, P291.dil_one, e] at k
  simp only [image_id] at k
  refine Measure.ext fun B hB => ?_
  have h1 := measure_inter_add_sdiff (μ := cl h) B (measurableSet_singleton (0 : ℝ))
  have h2 := measure_inter_add_sdiff (μ := cr h) B (measurableSet_singleton (0 : ℝ))
  rw [← h1, ← h2, measure_mono_null inter_subset_right (H.atom 0), measure_mono_null inter_subset_right (cr_off h)]
  exact congrArg _ (k _ (fun x hx => hx.2) (MeasurableSet.diff hB (measurableSet_singleton _))).symm

theorem len_cl (H : Fl h) (s : Side) : len 2 s h = P291.unit * cl h s.ray := by
  show lenM 2 h s.ray = _
  rw [P291.lenM_two, Measure.smul_apply, smul_eq_mul, cl_eq H]

theorem right_ray : Side.right.ray = Ioi 0 := by
  ext x; show 0 < (1 : ℝ) * x ↔ 0 < x; rw [one_mul]
theorem left_ray : Side.left.ray = Iio 0 := by
  ext x; show 0 < (-1 : ℝ) * x ↔ x < 0; constructor <;> intro h <;> linarith

/-- What is used of the surface before the opening is moved. -/
structure Mv (h : HField) : Prop where
  fl : Fl h
  fin : ∀ s, len 2 s h < ⊤
  area : Af h

theorem ae_mv : ∀ᵐ h ∂D3, Mv h := by
  obtain ⟨G, -, -, g3, g4⟩ := exists_bd
  filter_upwards [g3, P432.three_fl] with h h1 h2 using ⟨h2, (g4 h h1).fin, (g4 h h1).area⟩

/-- **The surface with moved opening.** -/
theorem Mv.move (M : Mv h) {t : ℝ} (h0 : 0 < t) (h1 : t < (len 2 .right h).toReal) :
    Bd (moveStart 2 .right t h) ∧ len 2 .right (moveStart 2 .right t h) = ENNReal.ofReal ((len 2 .right h).toReal - t) ∧
      len 2 .left (moveStart 2 .right t h) = len 2 .left h + ENNReal.ofReal t := by
  have H := M.fl
  have hf := M.fin .right
  have hfm : IsFiniteMeasure (bank 2 h .right) := ⟨by rw [← P291.len_bank]; exact hf⟩
  have hb : ENNReal.ofReal t < bank 2 h .right (Ioi 0) := by
    rw [P432.bank_Ioi, ← ENNReal.ofReal_toReal hf.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (h0.trans h1)).2 h1
  have e1 := P430.q_len (m := bank 2 h .right) (fun x => P291.bank_atom H.nice .right x) hb h0
  set y := P430.q (bank 2 h .right) t
  have hy : 0 < y := by
    by_contra hn
    rw [Ioc_eq_empty (by simpa using hn), measure_empty] at e1
    exact (ENNReal.ofReal_pos.2 h0).ne e1
  have ey : pointAt 2 .right t h = y := one_mul y
  have hm : moveStart 2 .right t h = chg 2 hWin (af 1 y) h := by
    unfold S41.moveStart; rw [ey, af_add]
  have k := (P291.cg_chart flat_all H.cg (af_edge one_pos y (I := univ) (J := univ) isOpen_univ fun _ _ => mem_univ _)).2
  have Hm : Fl (chg 2 hWin (af 1 y) h) := H.aff one_pos y
  have im : ∀ B : Set ℝ, (fun x : ℝ => 1 * x + y) '' B = (fun x => x - y) ⁻¹' B := fun B => by
    ext x; constructor
    · rintro ⟨z, hz, rfl⟩
      show 1 * z + y - y ∈ B
      rwa [one_mul, add_sub_cancel_right]
    · intro hx; exact ⟨x - y, hx, by simp⟩
  have e2 : (fun x : ℝ => 1 * x + y) '' Ioi 0 = Ioi y := by rw [im]; ext x; simp
  have e2' : (fun x : ℝ => 1 * x + y) '' Iio 0 = Iio y := by rw [im]; ext x; simp
  have e3 : bank 2 h .right (Ioi y) = P291.unit * cr h (Ioi y) := by
    rw [P291.bank_apply h .right (B := Ioi y) (fun x hx => hy.trans hx) measurableSet_Ioi]
    congr 2
    ext x; constructor
    · rintro ⟨z, hz, rfl⟩
      show y < (1 : ℝ) * z
      rw [one_mul]; exact hz
    · intro hx; exact ⟨x, hx, one_mul x⟩
  have e3' : bank 2 h .right (Ioc 0 y) = P291.unit * cr h (Ioc 0 y) := by
    rw [P291.bank_apply h .right (B := Ioc 0 y) (fun x hx => hx.1) measurableSet_Ioc]
    congr 2
    ext x; constructor
    · rintro ⟨z, hz, rfl⟩
      show 0 < (1 : ℝ) * z ∧ (1 : ℝ) * z ≤ y
      rw [one_mul]; exact hz
    · intro hx; exact ⟨x, hx, one_mul x⟩
  have r1 : len 2 .right (moveStart 2 .right t h) = ENNReal.ofReal ((len 2 .right h).toReal - t) := by
    rw [hm, len_cl Hm, right_ray]
    have e4 : cl (chg 2 hWin (af 1 y) h) (Ioi 0) = cl h (Ioi y) := by rw [← e2]; exact k _ (subset_univ _) measurableSet_Ioi
    rw [e4, cl_eq H, ← e3]
    have e5 := P432.bank_split h .right hy
    rw [e1] at e5
    have hle : bank 2 h .right (Ioi y) = len 2 .right h - ENNReal.ofReal t := by
      rw [← e5, ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top]
    rw [hle, ENNReal.ofReal_sub _ h0.le, ENNReal.ofReal_toReal hf.ne]
  have r2 : len 2 .left (moveStart 2 .right t h) = len 2 .left h + ENNReal.ofReal t := by
    rw [hm, len_cl Hm, left_ray]
    have e4 : cl (chg 2 hWin (af 1 y) h) (Iio 0) = cl h (Iio y) := by rw [← e2']; exact k _ (subset_univ _) measurableSet_Iio
    have e5 : cl h (Iio y) = cl h (Iio 0) + cl h (Ioc 0 y) := by
      have hd : Disjoint (Iio (0 : ℝ)) (Ioc 0 y) := disjoint_left.2 fun x hx hx' => lt_asymm hx hx'.1
      rw [← measure_union hd measurableSet_Ioc]
      refine le_antisymm ?_ ?_
      · refine (measure_mono (t := (Iio 0 ∪ Ioc 0 y) ∪ {0}) fun x hx => ?_).trans ((measure_union_le _ _).trans (by rw [H.atom, add_zero]))
        rcases lt_trichotomy x 0 with hx0 | hx0 | hx0
        · exact Or.inl (Or.inl hx0)
        · exact Or.inr hx0
        · exact Or.inl (Or.inr ⟨hx0, le_of_lt hx⟩)
      · refine (measure_mono (t := Iio y ∪ {y}) fun x hx => ?_).trans ((measure_union_le _ _).trans (by rw [H.atom, add_zero]))
        rcases hx with hx | hx
        · exact Or.inl (lt_trans hx hy)
        · exact hx.2.lt_or_eq.imp id id
    rw [e4, e5, mul_add, ← left_ray, ← len_cl H, cl_eq H, ← e3', e1]
  refine ⟨⟨by rw [hm]; exact Hm.nice, fun s => ?_, ?_⟩, r1, r2⟩
  · cases s
    · rw [r2]; exact ENNReal.add_lt_top.2 ⟨M.fin _, ENNReal.ofReal_lt_top⟩
    · rw [r1]; exact ENNReal.ofReal_lt_top
  · rw [hm]; exact M.area.chart (S34J1.conf_aff y one_pos)

/-! ## The canonical chart -/

/-- The canonical chart, as a Borel function. -/
def cn (h : HField) : HField := dl (Real.exp (Real.log (if P282.Mass 2 h then medianRadius 2 h else 1))) h

theorem measurable_cn : Measurable cn := by
  have m1 : Measurable fun h : HField => (Real.log (if P282.Mass 2 h then medianRadius 2 h else 1), h) :=
    (Real.measurable_log.comp (P282.measurable_median 2)).prodMk measurable_id
  exact Measurable.comp (g := fun q : ℝ × HField => dl (Real.exp q.1) q.2) (f := fun h : HField => (Real.log (if P282.Mass 2 h then medianRadius 2 h else 1), h))
    meas_dle₂ m1

theorem cn_dl (h : HField) : ∃ a : ℝ, 0 < a ∧ cn h = dl a h := ⟨_, Real.exp_pos _, rfl⟩

theorem cn_eq (H : P282.Mass 2 h) : cn h = canon 2 h := by
  unfold cn canon dl
  rw [ite_eq_left H, Real.exp_log (P282.median_pos le_rfl H)]

/-- **The state of a bead.** -/
theorem Bd.state (B : Bd h) : state 2 h = st0 (cn h) := by rw [cn_eq B.mass]; rfl

theorem Bd.cn_af (B : Bd h) : Af (cn h) := by obtain ⟨a, ha, e⟩ := cn_dl h; rw [e]; exact B.area.dil ha
theorem Bd.cn_at (B : Bd h) : at' (cn h) = at' h := by obtain ⟨a, ha, e⟩ := cn_dl h; rw [e]; exact B.area.at_dil ha
theorem Bd.cn_wr (B : Bd h) {Θ : HField → ℝ≥0∞} (hΘ : Measurable Θ) : wr Θ (cn h) = wr Θ h := by
  obtain ⟨a, ha, e⟩ := cn_dl h; rw [e]; exact B.area.wr_dil hΘ ha

end CriticalFK.P435
