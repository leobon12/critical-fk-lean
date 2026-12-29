import CriticalFK.P290Tran
import CriticalFK.P290Ray
import CriticalFK.P290Shape

/-! P290, 23: deterministic facts on the pieces of one cut disk, and the length of a segment of the real line in the limit. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open IGBlueprint.Lib.N5_3Fin (Good)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P290
open CriticalFK.S41
open MoT.S13V (PieceOn sumOf)
open MoT.Anc (outerImage)

/-- The field of a piece. -/
abbrev fd (γ : ℝ) (h : HField) (q : Piece) : HField := chg γ hWin (localCoord q.F) h

variable {γ : ℝ} {c : Curve} {s s' : Side} {p q : Piece}

theorem dom_comp (hp : PieceOn c s p) : IsComp (half \ c.trace) p.U := by
  have h := hp.1
  rwa [S12E1.half_walls] at h

/-- Two pieces with a common point are the same piece, on the same side. -/
theorem same_dom (hc : Good c) (hp : PieceOn c s p) (hq : PieceOn c s' q) {z : Sph} (h1 : z ∈ p.U) (h2 : z ∈ q.U) : s = s' ∧ p.U = q.U := by
  have e := Sk15.comp_eq_of_mem (dom_comp hp) (dom_comp hq) h1 h2
  obtain ⟨t, -, ht⟩ := S13C1.comp_side hc (dom_comp hp)
  exact ⟨(ht s ⟨p, hp, rfl⟩).trans (ht s' ⟨q, hq, e.symm⟩).symm, e⟩

theorem pole_half : pole ∉ half := fun hx => by obtain ⟨z, -, e⟩ := hx; exact OnePoint.coe_ne_infty z e

theorem chart_mem (hp : PieceOn c s p) {z : ℂ} (hz : z ∈ H) : pt (localCoord p.F z) ∈ p.U := by
  have hs : p.U ⊆ half := by
    obtain ⟨z, -, e⟩ := hp.1
    rw [e]; exact (connectedComponentIn_subset _ _).trans sdiff_subset
  exact (S13C0.chart_fin (hp.2 .left).1 fun h => pole_half (hs h)).2.2.mapsTo hz

/-- Charts of one domain differ by a dilation. -/
theorem dom_dil (hc : Good c) (hp : PieceOn c s p) (hq : PieceOn c s q) (hU : p.U = q.U) :
    ∃ a : ℝ, 0 < a ∧ (∀ z ∈ H, localCoord p.F z = localCoord q.F (a * z)) ∧ ∀ (γ : ℝ) (h : HField), fd γ h p = dil γ a (fd γ h q) := by
  obtain ⟨a, ha, h1, -⟩ := S13C0.determined (goodWalls_of hc (sideOf s)) hp hq hU pole_half
  refine ⟨a, ha, fun z hz => congrArg value (h1 z hz), fun γ h => ?_⟩
  unfold fd dil
  rw [chg_comp γ (P291.piece_conf hq) (conf_mul_half ha)]
  exact S13C0.chg_congr h fun z hz => congrArg value (h1 z hz)

/-- **The order of the pieces is the order of their outer boundaries.** -/
theorem ord_out (hc : Good c) (hp : PieceOn c s p) (hq : PieceOn c s q) (hU : p.U ≠ q.U) {v w : ℝ} (hv : v ∈ outerImage p.F s (Ioi 0))
    (hw : w ∈ outerImage q.F s (Ioi 0)) : p.a .left < q.a .left ↔ s.sign * v < s.sign * w := by
  obtain ⟨y, my, hy⟩ := S13C0.ray_run s
  rw [S13P1.outer_eq hp] at hv
  rw [S13P1.outer_eq hq] at hw
  obtain ⟨t, ht, e⟩ := hv
  obtain ⟨t', ht', e'⟩ := hw
  have m : t ∈ Ioo (0 : ℝ) 1 := ⟨(S13P1.mem_a hp s).1.trans_lt ht.1, ht.2.trans_le (S13P1.mem_b hp s).2⟩
  have m' : t' ∈ Ioo (0 : ℝ) 1 := ⟨(S13P1.mem_a hq s).1.trans_lt ht'.1, ht'.2.trans_le (S13P1.mem_b hq s).2⟩
  have k : ∀ {t v}, t ∈ Ioo (0 : ℝ) 1 → (rayCurve s).run t = realPt v → s.sign * v = y t := fun {t v} m e => by
    rw [(hy t m).2] at e
    rw [← S13O.realPt_inj e, S13O.sign_mul_self]
  rw [k m e, k m' e', my.lt_iff_lt m m', S15B2.on_order hc hp hq .left, ← S15B2.on_order hc hp hq s]
  have key : ∀ {p q : Piece}, PieceOn c s p → PieceOn c s q → p.b s.opp ≤ q.a s.opp → p.b s ≤ q.a s := fun {p q} hp hq h =>
    (S13P1.le_iff hc (S13P1.mem_b hp _) (S13P1.mem_a hq _) (S13P1.mem_b hp _) (S13P1.mem_a hq _) (S13P1.meet_b hp) (S13P1.meet_a hq)).1 h
  rcases S15B2.on_apart hc hp hq hU with h | h
  · have h1 := key hp hq h
    exact iff_of_true ((ht.1.trans ht.2).trans_le h1) (ht.2.trans_le (h1.trans ht'.1.le))
  · have h1 := key hq hp h
    exact iff_of_false (not_lt.2 (((ht'.1.trans ht'.2).trans_le h1).le)) (not_lt.2 (ht'.2.le.trans (h1.trans ht.1.le)))

/-- The chart on the outer ray. -/
theorem ray_map (hc : Good c) (hp : PieceOn c s p) : RayMap s.sign (localCoord p.F) := by
  obtain ⟨G, hG, -, -, e⟩ := S13O.outer_ray hp
  have hC := P291.piece_conf hp
  refine ⟨hC.diff, hC.maps, (P291.coord_cont hc hp).mono ?_, fun z h0 hz => ?_⟩
  · rintro z (hz | ⟨h0, hz⟩)
    · exact Or.inl hz
    · refine Or.inr ⟨z.re, fun h => ?_, Complex.ext (by simp) (by simp [h0])⟩
      rw [mem_singleton_iff.1 h] at hz; simp at hz
  · have e1 := e _ hz
    rw [P291.sgn] at e1
    have ez : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h0])
    have e2 : localCoord p.F z = ((s.sign * G (s.sign * z.re) : ℝ) : ℂ) := by
      rw [ez]; exact congrArg value e1
    rw [e2]
    refine ⟨Complex.ofReal_im _, ?_⟩
    rw [Complex.ofReal_re, P291.sgn]; exact hG _ hz

/-- The function on the outer ray. -/
theorem ray_fun (hp : PieceOn c s p) : ∃ G : ℝ → ℝ, (∀ x > 0, 0 < G x) ∧ StrictMonoOn G (Ioi 0) ∧ ContinuousOn G (Ioi 0) ∧
    (∀ x > 0, localCoord p.F ((s.sign * x : ℝ) : ℂ) = ((s.sign * G x : ℝ) : ℂ)) ∧
    (∀ x > 0, s.sign * G x ∈ outerImage p.F s (Ioi 0)) ∧
    ∀ v, G 1 ≤ s.sign * v → s.sign * v ≤ G 2 → v ∈ outerImage p.F s (Icc 1 2) := by
  obtain ⟨G, hG, mG, cG, e⟩ := S13O.outer_ray hp
  refine ⟨G, hG, mG, cG, fun x hx => congrArg value (e x hx), fun x hx => ⟨x, hx, e x hx⟩, fun v h1 h2 => ?_⟩
  obtain ⟨x, hx, ex⟩ := intermediate_value_Icc one_le_two (cG.mono fun x hx => zero_lt_one.trans_le hx.1) ⟨h1, h2⟩
  refine ⟨x, hx, ?_⟩
  rw [e x (zero_lt_one.trans_le hx.1), ex, P291.sgn]

/-- A list exists. -/
theorem exists_list (hc : Good c) (γ : ℝ) (h : HField) (s : Side) : (∃ d : CutData, d.Of γ half (walls (sideOf s)) (Cut.raw (h, c))) ∧
    ∀ d : CutData, d.Of γ half (walls (sideOf s)) (Cut.raw (h, c)) → Cut.side γ s (h, c) = plainBeads γ d.out :=
  S13C0.sector_chain (γ := γ) (S13C0.labelled_single _) _ fun j l h' c' e => by
    rw [(P291.raw_some e).2.2.2]; exact goodWalls_of hc _

/-- One piece in the sum over the pieces. -/
theorem piece_le (hc : Good c) {h : HField} (f : Bead γ → ℝ≥0∞) (hq : PieceOn c s q) : f (Bead.of γ (fd γ h q)) ≤ sumOf f (Cut.side γ s (h, c)) := by
  obtain ⟨⟨d, hd⟩, h2⟩ := exists_list hc γ h s
  rw [h2 d hd, S13V.sumOf_beads]
  obtain ⟨m, hm, hi, hU⟩ := hd.2.2.1 0 _ _ _ (P291.raw_zero (h, c)) q hq
  obtain ⟨⟨l, g⟩, hg⟩ := Option.isSome_iff_exists.1 hm
  obtain ⟨l', h', c', e1, e2, e3⟩ := hd.1 m l g hg
  obtain ⟨-, -, eh, ec⟩ := P291.raw_some e1
  rw [ec] at e2
  rw [eh] at e3
  have e4 : Bead.of γ (fd γ h q) = Bead.of γ (fieldAt d.out m) := by
    rw [P285.fieldAt_eq, hg]
    show _ = Bead.of γ g
    rw [e3]
    exact S13C0.same_surface (V := hWin) (goodWalls_of hc _) (Subset.rfl : half ⊆ onSphere hWin) hq e2 hU.symm h
  rw [e4]
  refine le_trans (le_of_eq ?_) (ENNReal.le_tsum m)
  rw [ite_eq_left hm]

/-! ## Segments -/

/-- A segment on the ray `s`. -/
def seg (s : Side) (a b : ℝ) : Set ℝ := {v | a ≤ s.sign * v ∧ s.sign * v ≤ b}

theorem seg_tendsto {γ : ℕ → ℝ} {h : ℕ → HField} {h₀ : HField} (H : Tr γ h h₀) (s : Side) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun n => lenM (γ n) (h n) (seg s a b)) atTop (𝓝 (lenM 2 h₀ (seg s a b))) ∧ 0 < lenM 2 h₀ (seg s a b) := by
  have hb := ha.trans hab
  let r : ℝ → ℝ := fun x => (x ^ 2 - 1) / (x ^ 2 + 1)
  let A₁ : Set ℂ := {w | r a ≤ w.re}
  let A₂ : Set ℂ := {w | w.re ≤ r b}
  let A₃ : Set ℂ := {w | 0 ≤ s.sign * -w.im}
  have c1 : IsClosed A₁ := isClosed_le continuous_const Complex.continuous_re
  have c2 : IsClosed A₂ := isClosed_le Complex.continuous_re continuous_const
  have c3 : IsClosed A₃ := isClosed_le continuous_const (continuous_const.mul Complex.continuous_im.neg)
  have hA : MeasurableSet (A₁ ∩ A₂ ∩ A₃) := ((c1.inter c2).inter c3).measurableSet
  have r_iff : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → (r x ≤ r y ↔ x ≤ y) := fun {x y} hx hy => by
    show (x ^ 2 - 1) / (x ^ 2 + 1) ≤ (y ^ 2 - 1) / (y ^ 2 + 1) ↔ _
    rw [div_le_div_iff₀ (by positivity) (by positivity), ← sq_le_sq₀ hx hy]
    constructor <;> intro h <;> nlinarith
  have rs : ∀ x : ℝ, r x = r (s.sign * x) := fun x => by
    show (x ^ 2 - 1) / (x ^ 2 + 1) = ((s.sign * x) ^ 2 - 1) / ((s.sign * x) ^ 2 + 1)
    have : (s.sign * x) ^ 2 = x ^ 2 := by cases s <;> simp [Side.sign]
    rw [this]
  have e : ∀ x : ℝ, x ≠ 0 → (S04.cayley x ∈ A₁ ∩ A₂ ∩ A₃ ↔ x ∈ seg s a b) := fun x hx => by
    have hp : (0 : ℝ) < x ^ 2 + 1 := by positivity
    rw [P283.cayley_real]
    show ((r a ≤ r x ∧ r x ≤ r b) ∧ 0 ≤ s.sign * -(-(2 * x) / (x ^ 2 + 1))) ↔ _
    rw [show s.sign * -(-(2 * x) / (x ^ 2 + 1)) = s.sign * x * (2 / (x ^ 2 + 1)) by ring, mul_nonneg_iff_of_pos_right (by positivity), rs x]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨(r_iff ha.le h3).1 h1, (r_iff h3 hb.le).1 h2⟩
    · rintro ⟨h1, h2⟩
      have h3 := ha.le.trans h1
      exact ⟨⟨(r_iff ha.le h3).2 h1, (r_iff h3 hb.le).2 h2⟩, h3⟩
  have hat : ∀ x, lenM 2 h₀ {x} = 0 := fun x => by rw [P291.lenM_two, Measure.smul_apply, smul_eq_mul, H.nice.atom, mul_zero]
  have pt0 : ∀ x : ℝ, P283.disc 2 h₀ {w : ℂ | w.re = r x} = 0 := fun x => by
    have hm : MeasurableSet {w : ℂ | w.re = r x} := (isClosed_eq Complex.continuous_re continuous_const).measurableSet
    rw [P283.disc_set 2 h₀ hm (T := {x, -x}) fun y hy => ?_]
    · refine le_antisymm ((measure_union_le {x} {-x}).trans ?_) bot_le
      rw [hat, hat, add_zero]
    · have hp : (y ^ 2 + 1 : ℝ) ≠ 0 := by positivity
      have hp' : (x ^ 2 + 1 : ℝ) ≠ 0 := by positivity
      rw [P283.cayley_real]
      show (y ^ 2 - 1) / (y ^ 2 + 1) = (x ^ 2 - 1) / (x ^ 2 + 1) ↔ y = x ∨ y = -x
      rw [div_eq_div_iff hp hp', ← sq_eq_sq_iff_eq_or_eq_neg]
      constructor <;> intro h <;> nlinarith
  have im0 : P283.disc 2 h₀ {w : ℂ | 0 = s.sign * -w.im} = 0 := by
    have hm : MeasurableSet {w : ℂ | 0 = s.sign * -w.im} := (isClosed_eq continuous_const (continuous_const.mul Complex.continuous_im.neg)).measurableSet
    rw [P283.disc_set 2 h₀ hm (T := ∅) fun x hx => ?_, measure_empty]
    have hp : (0 : ℝ) < x ^ 2 + 1 := by positivity
    rw [P283.cayley_real]
    refine iff_of_false (fun h' => ?_) (notMem_empty x)
    exact mul_ne_zero (P291.sgn_ne s) (by rw [neg_div, neg_neg]; exact div_ne_zero (mul_ne_zero two_ne_zero hx) hp.ne') (Eq.symm h')
  have hf : P283.disc 2 h₀ (frontier (A₁ ∩ A₂ ∩ A₃)) = 0 := by
    have k1 : frontier A₁ ⊆ {w : ℂ | w.re = r a} := (frontier_le_subset_eq continuous_const Complex.continuous_re).trans fun w hw => Eq.symm hw
    have k2 : frontier A₂ ⊆ {w : ℂ | w.re = r b} := frontier_le_subset_eq Complex.continuous_re continuous_const
    have k3 : frontier A₃ ⊆ {w : ℂ | 0 = s.sign * -w.im} := frontier_le_subset_eq continuous_const (continuous_const.mul Complex.continuous_im.neg)
    refine measure_mono_null (t := {w : ℂ | w.re = r a} ∪ {w : ℂ | w.re = r b} ∪ {w : ℂ | 0 = s.sign * -w.im}) ?_
      (measure_union_null (measure_union_null (pt0 a) (pt0 b)) im0)
    intro w hw
    rcases frontier_inter_subset _ _ hw with h | h
    · rcases frontier_inter_subset _ _ h.1 with h' | h'
      · exact Or.inl (Or.inl (k1 h'.1))
      · exact Or.inl (Or.inr (k2 h'.2))
    · exact Or.inr (k3 h.2)
  have h1 := P283.univ_tendsto H.good H.good₀ H.disc hf
  simp only [P283.disc_set _ _ hA e] at h1
  refine ⟨h1, ?_⟩
  let O : Set ℝ := {v | a < s.sign * v ∧ s.sign * v < b}
  have hO : IsOpen O := (isOpen_lt continuous_const (continuous_const.mul continuous_id)).inter (isOpen_lt (continuous_const.mul continuous_id) continuous_const)
  have h2 : 0 < P291.cr h₀ O := H.nice.full O hO ⟨s.sign * ((a + b) / 2), by
    show a < s.sign * (s.sign * ((a + b) / 2)) ∧ s.sign * (s.sign * ((a + b) / 2)) < b
    rw [P291.sgn]; constructor <;> linarith⟩ fun x hx h => by
      rw [mem_singleton_iff.1 h] at hx
      have := hx.1; simp at this; linarith
  refine lt_of_lt_of_le ?_ (measure_mono (show O ⊆ seg s a b from fun v hv => ⟨hv.1.le, hv.2.le⟩))
  rw [P291.lenM_two, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (P283.scale_pos P283.near_two)).ne' h2.ne'

end CriticalFK.P290
