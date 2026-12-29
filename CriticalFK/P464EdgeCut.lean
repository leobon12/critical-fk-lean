import CriticalFK.P464Edge

/-! P464, `Q13_grid`, 15: the splitting by the extra line, as a `Cut` with the data `uO`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib CriticalFK.P25
open IGBlueprint.Lib.N4_5J (PointMean)
open IGBlueprint.Lib.N4_5K (gCF offTr offTr_sub)
open scoped ENNReal Classical
namespace CriticalFK.P464

/-- Translation of a weak chart. -/
theorem wk_shift (x : ℝ) : Wk fun z => z + (x : ℂ) :=
  ⟨fun z hz => by show 0 < (z + x).im; have h : 0 < z.im := hz; simpa using h, fun a _ b _ h => add_right_cancel h,
    (differentiable_id.add_const _).differentiableOn⟩

theorem Vw_shift (x : ℝ) : Vw (fun z => z + (x : ℂ)) = H := by
  refine Subset.antisymm (wk_shift x).V_sub fun z hz => ⟨z - x, ?_, by simp⟩
  show 0 < (z - x).im; have h : 0 < z.im := hz; simpa using h

/-- The pockets of the extra line, with the three cases on the left. -/
def eA : Ix × Fin 3 → Set Curve
  | ((.right, n), k) => if k = 0 then okw we (.right, n) else ∅
  | ((.left, n), k) => okw we (.left, n) ∩ (if k = 0 then (K1 n)ᶜ ∩ (K2 n)ᶜ else if k = 1 then K1 n else K2 n \ K1 n)

/-- Their charts. -/
def eF (i : Ix × Fin 3) (c : Curve) : ℂ → ℂ :=
  localCoord (kw we i.1 c) ∘ fun z => z + ((if i.2 = 0 ∧ i.1.1 = .left then x0 i.1.2 c else 0 : ℝ) : ℂ)

/-- Their data. -/
def eu (i : Ix × Fin 3) : ℂ → ℝ := match i.1.1 with
  | .right => two (-Real.pi) (-(Real.pi / 2))
  | .left => if i.2 = 1 then fun _ => 0 else two (Real.pi / 2) 0

theorem eA_ok {i : Ix × Fin 3} {c : Curve} (h : c ∈ eA i) : c ∈ okw we i.1 := by
  obtain ⟨⟨s, n⟩, k⟩ := i
  rcases s with _ | _
  · exact h.1
  · unfold eA at h; simp only at h
    split_ifs at h
    · exact h
    · exact absurd h (notMem_empty _)

theorem eA_one {i j : Ix} {k l : Fin 3} {c : Curve} (h : c ∈ eA (i, k)) (h' : c ∈ eA (j, l)) (hij : i = j) : k = l := by
  subst hij
  obtain ⟨s, n⟩ := i
  rcases s with _ | _
  · have h1 := h.2; have h2 := h'.2
    fin_cases k <;> fin_cases l <;> simp at h1 h2 ⊢ <;> tauto
  · unfold eA at h h'; simp only at h h'
    split_ifs at h h' with h1 h2
    · rw [h1, h2]
    · exact absurd h' (notMem_empty _)
    · exact absurd h (notMem_empty _)
    · exact absurd h (notMem_empty _)

theorem eV (i : Ix × Fin 3) (c : Curve) : Vw (eF i c) = V (kw we i.1 c) := by
  unfold eF; rw [Vw_comp, Vw_shift]; rfl

theorem eu_le (i : Ix × Fin 3) {z : ℂ} (hz : z ∈ H) : |eu i z| ≤ Real.pi := by
  have hp := Real.pi_pos
  unfold eu
  rcases i.1.1 with _ | _
  · simp only; split_ifs
    · rw [abs_zero]; exact hp.le
    · exact abs_le.2 (two_mem hz ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)
  · exact abs_le.2 (two_mem hz ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)

theorem edge_cls : Cls eA eF eu Real.pi where
  mA := by
    rintro ⟨⟨s, n⟩, k⟩
    have h := okw_meas we_legal (s, n)
    rcases s with _ | _
    · refine h.inter ?_
      split_ifs
      · exact (K1_meas n).compl.inter (K2_meas n).compl
      · exact K1_meas n
      · exact (K2_meas n).diff (K1_meas n)
    · unfold eA; simp only; split_ifs
      · exact h
      · exact MeasurableSet.empty
  wk i c := (wk_gd (kw_gd _ _)).comp (wk_shift _)
  mF i z hz := by
    have h1 := w_joint (Ω := Curve) (F := fun c => localCoord (kw we i.1 c)) (fun c => wk_gd (kw_gd _ _)) (fun z _ =>
      Lib.N34_4.OfChordMeas.measurable_value.comp (kw_meas we_legal i.1 _))
    have h2 : Measurable fun c : Curve => (if i.2 = 0 ∧ i.1.1 = .left then x0 i.1.2 c else 0 : ℝ) := by
      split_ifs
      · exact x0_meas _
      · exact measurable_const
    have h3 : Measurable fun c : Curve => (c, (⟨z + ((if i.2 = 0 ∧ i.1.1 = .left then x0 i.1.2 c else 0 : ℝ) : ℂ), (wk_shift _).maps hz⟩ : H)) :=
      measurable_id.prodMk (((Complex.measurable_ofReal.comp h2).const_add z).subtype_mk)
    exact h1.comp h3
  dj := by
    rintro c ⟨i, k⟩ ⟨j, l⟩ hij h1 h2
    rw [eV, eV]
    by_cases e : i = j
    · exact absurd (Prod.ext e (eA_one h1 h2 e)) hij
    · exact kw_disj e (eA_ok h1) (eA_ok h2)
  mu i := by
    unfold eu
    rcases i.1.1 with _ | _
    · simp only; split_ifs
      · exact measurable_const
      · exact measurable_two _ _
    · exact measurable_two _ _
  bu i z hz := eu_le i hz
  B0 := Real.pi_pos.le

theorem edge_reg {c : Curve} (h : ∀ z ∈ H \ c.finiteTrace, ∃ i, c ∈ okw we i ∧ z ∈ V (kw we i c)) : rgn eA eF c = offTr c := by
  ext z
  constructor
  · intro hz
    obtain ⟨i, hi, hz⟩ := mem_iUnion.1 hz
    rw [eV] at hz
    obtain ⟨y, -, e⟩ := kw_comp (eA_ok hi)
    rw [e] at hz; exact connectedComponentIn_subset _ _ hz
  · intro hz
    obtain ⟨⟨s, n⟩, hi, hz'⟩ := h z hz
    have : ∃ k, c ∈ eA ((s, n), k) := by
      rcases s with _ | _
      · by_cases h1 : c ∈ K1 n
        · exact ⟨1, hi, by simpa using h1⟩
        · by_cases h2 : c ∈ K2 n
          · exact ⟨2, hi, by simpa using ⟨h2, h1⟩⟩
          · exact ⟨0, hi, by simpa using ⟨h1, h2⟩⟩
      · exact ⟨0, by show c ∈ (if (0 : Fin 3) = 0 then okw we (.right, n) else ∅); rw [ite_eq_left rfl]; exact hi⟩
    obtain ⟨k, hk⟩ := this
    exact mem_iUnion.2 ⟨((s, n), k), hk, by rw [eV]; exact hz'⟩

/-- The mean in the cells. -/
theorem edge_val {c : Curve} (hN : Nice we c) {i : Ix × Fin 3} (hi : c ∈ eA i) {z : ℂ} (hz : z ∈ H) :
    mc we c (eF i c z) = -(Real.pi / 2) - eu i z := by
  have hok := eA_ok hi
  have hm := hN.mean _ hok.1.1
  have hp := Real.pi_pos.ne'
  obtain ⟨⟨s, n⟩, k⟩ := i
  rcases s with _ | _
  · fin_cases k
    · have h1 : c ∉ K1 n ∧ c ∉ K2 n := by simpa using hi.2
      show mc we c (localCoord (kw we (.left, n) c) (z + ((if (0 : Fin 3) = 0 ∧ Side.left = .left then x0 n c else 0 : ℝ) : ℂ))) = _
      rw [ite_eq_left ⟨rfl, rfl⟩, mean_K0 hok hm h1.1 h1.2 hz]
      show _ = -(Real.pi / 2) - two (Real.pi / 2) 0 z
      unfold two; field_simp; ring
    · have h1 : c ∈ K1 n := by simpa using hi.2
      show mc we c (localCoord (kw we (.left, n) c) (z + ((0 : ℝ) : ℂ))) = _
      rw [Complex.ofReal_zero, add_zero, mean_K1 hok hm h1 hz]
      show _ = -(Real.pi / 2) - 0
      ring
    · have h1 : c ∈ K2 n ∧ c ∉ K1 n := by simpa using hi.2
      show mc we c (localCoord (kw we (.left, n) c) (z + ((0 : ℝ) : ℂ))) = _
      rw [Complex.ofReal_zero, add_zero, mean_K2 hok hm h1.1 hz]
      show _ = -(Real.pi / 2) - two (Real.pi / 2) 0 z
      unfold two; field_simp; ring
  · show mc we c (localCoord (kw we (.right, n) c) (z + ((if k = 0 ∧ Side.right = .left then x0 n c else 0 : ℝ) : ℂ))) = _
    rw [ite_eq_right (fun h => by simp at h), Complex.ofReal_zero, add_zero, mean_right hok hm hz]
    show _ = -(Real.pi / 2) - two (-Real.pi) (-(Real.pi / 2)) z
    unfold two; field_simp; ring

theorem uO_meas : Measurable uO := meas_tri _ _ _ _ _ _

/-- **The splitting of the domain which remains, by the extra line.** -/
theorem edge_cut : Cut (chordal 4 we) eA eF eu uO Real.pi := by
  have := ch_prob we_legal
  have hp := Real.pi_pos
  have h0 : Cls eA eF (fun i z => -(Real.pi / 2) - eu i z) (2 * Real.pi) := { edge_cls with
    mu := fun i => measurable_const.sub (edge_cls.mu i)
    bu := fun i z hz => by
      have := abs_le.1 (eu_le i hz)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    B0 := by linarith }
  have h1 := cut_of (w := we) (μ := chordal 4 we) (g := fun c => c) h0 (u0 := fun z => -(Real.pi / 2) - uO z) (measurable_const.sub uO_meas)
    (fun z hz => by
      have := abs_le.1 (uO_le hz)
      exact abs_le.2 ⟨by linarith, by linarith⟩) (fun z hz => (we_mean hz).symm) (whole_id we_legal)
    ((kw_all we_legal).mono fun c h => edge_reg h) ((ae_nice we_legal).mono fun c h => vol_of_dim h.dim)
    ((ae_nice we_legal).mono fun c h i hi z hz => edge_val h hi hz) (fun z hz => ch_off we_legal hz)
  have h2 := h1.neg (u' := fun i z => Real.pi / 2 + eu i z) (u0' := fun z => Real.pi / 2 + uO z) (fun i z => by ring) (fun z => by ring)
  exact h2.shift (-(Real.pi / 2)) (fun i z => by ring) (fun z => by ring) (fun i z hz => eu_le i hz) (fun z hz => uO_le hz)

end CriticalFK.P464
