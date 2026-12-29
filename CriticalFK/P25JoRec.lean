import CriticalFK.P25JoT1
import CriticalFK.P25JoSec
import CriticalFK.P25JoArc

/-! P25, Jordan cells: the recursion for the probability that a cell in an early pocket of the first line
touches the part of the boundary behind the target. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib
open IGBlueprint.Lib.N16_1Fin (Mob mob_translate translate_pt)
open SupercriticalConformalCovariance (IsConformalBijection)
open scoped ENNReal Classical
namespace CriticalFK.P25
attribute [-instance] IGBlueprint.curveTopology

theorem mob_gd {m : SphereMap} (hm : Mob m) : Gd m where
  cont := hm.cont.continuousOn
  inj := hm.bij.1.injOn
  maps := by
    rintro _ ⟨z, hz, rfl⟩
    rw [(mob_mem hm hz).1]; exact ⟨_, (mob_mem hm hz).2, rfl⟩
  diff := mob_diff hm

/-- The comparison of the angles for a chart which moves one part of the ray into another. -/
theorem arc_arg {F : SphereMap} (hF : Gd F) {s : Side} {t0 : ℝ}
    (h : ∀ x : ℝ, t0 < s.sign * x → ∃ y : ℝ, 1 < s.sign * y ∧ F (realPt x) = realPt y) {z : ℂ} (hz : z ∈ H) :
    (s = .left → (z - ((s.sign * t0 : ℝ) : ℂ)).arg ≤ (localCoord F z - ((s.sign * 1 : ℝ) : ℂ)).arg) ∧
      (s = .right → (localCoord F z - ((s.sign * 1 : ℝ) : ℂ)).arg ≤ (z - ((s.sign * t0 : ℝ) : ℂ)).arg) := by
  have h1 := mob_gd (mob_translate (s.sign * t0))
  have h2 := mob_gd (mob_translate (-(s.sign * 1)))
  have hG : Gd (IGBlueprint.translate ((-(s.sign * 1) : ℝ) : ℂ) ∘ F ∘ IGBlueprint.translate ((s.sign * t0 : ℝ) : ℂ)) :=
    h2.comp (hF.comp h1)
  have hv : z - ((s.sign * t0 : ℝ) : ℂ) ∈ H := by
    show 0 < (z - ((s.sign * t0 : ℝ) : ℂ)).im
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact hz
  have e : localCoord (IGBlueprint.translate ((-(s.sign * 1) : ℝ) : ℂ) ∘ F ∘
      IGBlueprint.translate ((s.sign * t0 : ℝ) : ℂ)) (z - ((s.sign * t0 : ℝ) : ℂ)) =
        localCoord F z - ((s.sign * 1 : ℝ) : ℂ) := by
    have e1 : localCoord (IGBlueprint.translate ((s.sign * t0 : ℝ) : ℂ)) (z - ((s.sign * t0 : ℝ) : ℂ)) = z := by
      show value (IGBlueprint.translate _ (IGBlueprint.pt _)) = _
      rw [translate_pt]
      show z - _ + _ = z
      ring
    rw [comp_coord (hF.comp h1) hv, comp_coord h1 hv, e1]
    show value (IGBlueprint.translate _ (IGBlueprint.pt _)) = _
    rw [translate_pt]
    show _ + _ = _
    push_cast; ring
  have hsq := sign_sq s
  have key : ∀ x : ℝ, 0 < s.sign * x → ∃ y : ℝ, 0 < s.sign * y ∧
      (IGBlueprint.translate ((-(s.sign * 1) : ℝ) : ℂ) ∘ F ∘ IGBlueprint.translate ((s.sign * t0 : ℝ) : ℂ))
        (IGBlueprint.pt x) = IGBlueprint.pt y := fun x hx => by
    obtain ⟨y, hy, e1⟩ := h (x + s.sign * t0) (by rw [mul_add, ← mul_assoc, hsq, one_mul]; linarith)
    refine ⟨y + -(s.sign * 1), by rw [mul_add, mul_neg, ← mul_assoc, hsq]; linarith, ?_⟩
    show IGBlueprint.translate _ (F (IGBlueprint.translate _ (realPt x))) = realPt _
    rw [trans_real, e1, trans_real]
  constructor
  · rintro rfl
    rw [← e]
    refine arg_le hG (fun x hx => ?_) hv
    obtain ⟨y, hy, e1⟩ := key x (by show 0 < (-1 : ℝ) * x; linarith)
    have : 0 < (-1 : ℝ) * y := hy
    exact ⟨y, by linarith, e1⟩
  · rintro rfl
    rw [← e]
    refine arg_ge hG (fun x hx => ?_) hv
    obtain ⟨y, hy, e1⟩ := key x (by show 0 < (1 : ℝ) * x; linarith)
    have : 0 < (1 : ℝ) * y := hy
    exact ⟨y, by linarith, e1⟩

/-- The first line has the point in a pocket on the side `s` which ends before the part behind the
target. -/
def Ev (s : Side) (w : ℂ) : Set Curve := {c | ∃ n, c ∈ oks (-1) (-1) (s, n) ∧
  w ∈ V (kd (-1) (-1) (s, n) c) ∧ (pk (-1) (-1) s n c).last ≤ c.firstTime (bh s 1)}

theorem meas_last : Measurable Pocket.last :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
    (comap_measurable fun p : Pocket => (p.side, p.first, p.last, p.dom, p.chart, p.arg,
      decide (ContinuousOn p.chart (closure half) ∧ ContinuousOn p.arg H)))))

theorem neg12 : (-2 : ℝ) < -1 := by norm_num

theorem meas_Ev (s : Side) (w : ℂ) : MeasurableSet (Ev s w) := by
  have e : Ev s w = ⋃ n, (oks (-1) (-1) (s, n) ∩ ({c | w ∈ V (kd (-1) (-1) (s, n) c)} ∩
      {c | (pk (-1) (-1) s n c).last ≤ c.firstTime (bh s 1)})) := by
    ext c; simp only [Ev, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
  rw [e]
  refine MeasurableSet.iUnion fun n => (oks_meas neg12 neg12 _).inter (MeasurableSet.inter ?_ ?_)
  · exact (measurable_id.prodMk measurable_const)
      (meas_image (kd_gd (s, n)) (fun z _ => kd_meas neg12 neg12 _ _)
        QuantumZipper.isOpen_H.measurableSet subset_rfl)
  · exact measurableSet_le (meas_last.comp ((pk_spec neg12 neg12 s).1 n))
      (N6_1C.measurable_firstTime (bh_closed s 1))

/-- The event does not depend on the list. -/
theorem Ev_iff (s : Side) (w : ℂ) : ∀ᵐ c ∂chordal 4 P431.trunk, c ∈ Ev s w ↔
    ∃ q : Pocket, q.ofChord c ∧ q.side = s ∧ w ∈ points q.dom ∧ q.last ≤ c.firstTime (bh s 1) := by
  filter_upwards [ae_gl, (pk_spec neg12 neg12 s).2] with c h1 h2
  constructor
  · rintro ⟨n, a1, a2, a3⟩
    exact ⟨_, a1.1.1, a1.1.2.1, by rwa [V_kd a1] at a2, a3⟩
  · rintro ⟨q, a1, a2, a3, a4⟩
    obtain ⟨n, a5, a6⟩ := h2 q a1 a2
    have a7 : c ∈ oks (-1) (-1) (s, n) := ⟨a5, h1.g1⟩
    refine ⟨n, a7, ?_, ?_⟩
    · rw [V_kd a7]
      show w ∈ points (pk (-1) (-1) s n c).dom
      rw [a6]; exact a3
    · rw [(MoT.S12G.same_pocket h1.g2 a7.1.1 a1 a6).2.2]; exact a4

theorem T1_ok1 (i : Ix) : (T1.S []).ok i = oks (-1) (-1) i := by
  rw [T1_root]
  show oks (wl _ _ _) (wr _ _ _) i = _
  rw [wl0, wr0]

theorem T1_kid1 (i : Ix) (c : Curve) : (T1.S []).kid i c = kd (-1) (-1) i c := by
  rw [T1_root]
  show kd (wl _ _ _) (wr _ _ _) i c = _
  rw [wl0, wr0]

theorem T1_ch1 (i : Ix) (ω : Om) : T1.ch [i] ω = kd (-1) (-1) i (ω []) := by
  rw [← T1_kid1]; rfl

/-- The point goes back to a fresh cell on the side `s`. -/
def Sf (s : Side) (w : ℂ) : Set Om := {ω | ω [] ∈ Ev s w} ∩ {ω | ∃ q : ℕ × ℕ, T1.on w [(s, q.1), (s, q.2)] ω}

section
variable {φ : ℂ → ℂ} {U : Window} (hφ : IsConformalBijection φ (points hWin) (points U)) (hU : BoundedDisk U)

/-- The two lines of a point in an early pocket. -/
theorem two_lines {ω : Om} {s : Side} {w : ℂ} (h1 : ω [] ∈ Ev s w) {j i : Ix} (h2 : T1.on w [j, i] ω) :
    i.1 = s ∧ ∃ q r : Pocket, q.ofChord (ω []) ∧ q.side = s ∧ q.last ≤ (ω []).firstTime (bh s 1) ∧
      r.ofChord (ω [i]) ∧ r.side = j.1 ∧ T1.ch [j, i] ω = q.chart ∘ r.chart ∧
      closure (T1.cs [j, i] ω) = q.chart '' closure (onSphere r.dom) := by
  obtain ⟨n, a1, a2, a3⟩ := h1
  have b1 := (T1_ok.on_cons.1 h2).1
  have hi : i = (s, n) := by
    have c1 : ω ∈ T1.ex [(s, n)] := ⟨trivial, by rw [T1_ok1]; exact a1⟩
    have := T1_ok.same_gen (ν := [i]) (ν' := [(s, n)]) rfl b1.1 c1 b1.2 (by rw [T1_ch1]; exact a2)
    exact (List.cons.inj this).1
  subst hi
  obtain ⟨c1, c2, c3, c4⟩ := cs_std T1_ok (T1_two (s, n)) h2.1.2
  have e : T1.ch [(s, n)] ω = (pk (-1) (-1) s n (ω [])).chart := by rw [T1_ch1]; exact kd_eq a1
  rw [e] at c2 c4
  exact ⟨rfl, _, _, a1.1.1, a1.1.2.1, a3, c1.1.1, c1.1.2.1, c2, c4⟩

include hφ hU

/-- **The recursion** for early pockets. -/
theorem rec_le (s : Side) {w : ℂ} (hw : w ∈ H) :
    T1.P ({ω | ω [] ∈ Ev s w} ∩ T1.ts (Typed.Nf p4 ty1) (bh s 1) w) ≤ T1.P (Sf s w) * uT p4 (bh s 1) w := by
  have hJ := bh_closed s 1
  have hGm : MeasurableSet {ω : Om | ω [] ∈ Ev s w} :=
    (measurable_pi_apply ([] : Nd) : Measurable fun ω : Om => ω []) (meas_Ev s w)
  have g1 : ∀ᵐ ω ∂T1.P, Gl (ω []) := T1_eval [] (by rw [T1_rlaw]; exact ae_gl)
  have g2 : ∀ᵐ ω ∂T1.P, ∀ i : Ix, N5_3Fin.Good (ω [i]) ∧ Disjoint (ω [i]).realTrace i.1.ray ∧
      P210.Near (ω [i]) i.1.opp := ae_all_iff.2 fun i => T1_eval [i] (T1_line i)
  set K : ℕ × ℕ → Set Om := fun q => {ω | ω [] ∈ Ev s w} ∩ {ω | T1.on w [(s, q.1), (s, q.2)] ω} with hK
  have hKm : ∀ q, MeasurableSet (K q) := fun q => hGm.inter (T1_ok.mon w _)
  have h1 : T1.P ({ω | ω [] ∈ Ev s w} ∩ T1.ts (Typed.Nf p4 ty1) (bh s 1) w) ≤
      T1.P (⋃ q, K q ∩ T1.ts (Typed.Nf p4 ty1) (bh s 1) w) := by
    refine measure_mono_ae ?_
    filter_upwards [g1, g2, T1_ok.ae_on hw] with ω a1 a2 a3 hω
    obtain ⟨b1, b2⟩ := hω
    obtain ⟨κ, c1, c2⟩ := a3 2
    obtain ⟨j, i, rfl⟩ : ∃ j i, κ = [j, i] := by
      rcases κ with _ | ⟨j, _ | ⟨i, _ | ⟨k, l⟩⟩⟩
      · simp at c1
      · simp at c1
      · exact ⟨j, i, rfl⟩
      · simp at c1
    obtain ⟨d1, q, r, d2, d3, d4, d5, d6, d7, d8⟩ := two_lines b1 c2
    obtain ⟨t, m⟩ := j
    obtain ⟨s', n⟩ := i
    obtain rfl : s' = s := d1
    obtain rfl | hne := eq_or_ne t s'
    · exact mem_iUnion.2 ⟨(m, n), ⟨b1, c2⟩, b2⟩
    · exfalso
      have ht : t = q.side.opp := by
        rw [d3]; revert hne
        rcases t with _ | _ <;> rcases s' with _ | _ <;> intro hne <;> first | rfl | exact absurd rfl hne
      obtain ⟨e1, e2, e3⟩ := a2 (s', n)
      have e4 := far_off a1 d2 (by rw [d3]; exact d4) e1 (by rw [d3]; exact e2) d5 (d6.trans ht)
        (by rw [d3]; exact e3)
      obtain ⟨ν, f1, f2, y, f3, f4⟩ := b2
      obtain ⟨l, rfl⟩ := below T1_ok (Nf1_tl _ _) c2 f1 f2
      have f5 := closure_mono (T1_ok.cs_append (ω := ω) (κ := [(t, m), (s', n)]) l) f3
      rw [d8] at f5
      rw [d3] at e4
      exact disjoint_left.1 e4 f5 f4
  have h2 : ∀ q, T1.P (K q ∩ T1.ts (Typed.Nf p4 ty1) (bh s 1) w) ≤ T1.P (K q) * uT p4 (bh s 1) w := by
    rintro ⟨m, n⟩
    refine sub_rec T1_ok (T0_ok p4) (T1_app (i := (s, n)) (j := (s, m)) rfl) (A' := Typed.Nf p4 (ty0 p4))
      (fun l => (Nf1_app (i := (s, n)) (j := (s, m)) rfl l).1)
      (fun l hl hl' => hl ((Nf1_app (i := (s, n)) (j := (s, m)) rfl l).2 hl')) (Nf1_tl _ _) hJ w hGm (fun q => ?_) ?_
    · have : spl [(s, m), (s, n)] q [] = q.1 [] := spl_not (short_not (by simp)) q
      show spl [(s, m), (s, n)] q [] ∈ Ev s w ↔ q.1 [] ∈ Ev s w
      rw [this]
    · filter_upwards [g1, g2] with ω a1 a2 b1 b2
      obtain ⟨-, q, r, d2, d3, d4, d5, d6, d7, d8⟩ := two_lines b1 b2
      obtain ⟨e1, e2, -⟩ := a2 (s, n)
      have hF : Gd (q.chart ∘ r.chart) := (gd_chart d2).1.comp (gd_chart d5).1
      have hz : iv (q.chart ∘ r.chart) w ∈ H ∧ localCoord (q.chart ∘ r.chart) (iv (q.chart ∘ r.chart) w) = w := by
        have := b2.2; rw [d7] at this; exact iv_mem this
      have key := near_arc a1 d2 (by rw [d3]; exact d4) e1 (by rw [d3]; exact e2) d5 (d6.trans d3.symm)
      rw [d3] at key
      rw [d7]
      rcases key with key | ⟨t0, k1, k2⟩
      · exact Or.inl key
      · refine Or.inr ⟨bh s t0, k1, uT_le hφ p4_ht0 hU hz.1 hw ?_⟩
        have := arc_arg hF k2 hz.1
        rw [hz.2] at this; exact this
  refine h1.trans ((measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum h2).trans ?_))
  rw [ENNReal.tsum_mul_right, ← measure_iUnion (fun q q' hqq => ?_) hKm]
  · refine mul_le_mul_left (measure_mono fun ω hω => ?_) _
    obtain ⟨q, a, b⟩ := mem_iUnion.1 hω
    exact ⟨a, q, b⟩
  · refine disjoint_left.2 fun ω ha hb => hqq ?_
    have := T1_ok.same_gen (ν := [(s, q.1), (s, q.2)]) (ν' := [(s, q'.1), (s, q'.2)]) rfl ha.2.1 hb.2.1 ha.2.2 hb.2.2
    simp only [List.cons.injEq, Prod.mk.injEq, true_and, and_true] at this
    exact Prod.ext this.1 this.2

end
end CriticalFK.P25
