import CriticalFK.P464Ni
import CriticalFK.P464Base
import CriticalFK.P460Law

/-! P464, `Q13_grid`, 19: **the splitting by the head of the trunk and the loops which it meets** (`kcut`): the pockets which the head has closed
and the pockets of the extra line are filled by trees which stop at the values `-2λ, 0, 2λ`. `fcut`: the cells with the value `0` are split
further into the loops; the result is a two-valued region (`frgn`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib CriticalFK.P25 CriticalFK.P201
open scoped ENNReal NNReal
namespace CriticalFK.P464

theorem lm_pi : lm4 = Real.pi / 2 := rfl

/-- The head of a line starts at `0`. -/
theorem sg_run0 {w : Word} {c : Curve} (h : Whole w c) (T : ℝ≥0) : (sg w T c).run 0 = IGBlueprint.pt 0 := by
  have hc := N4_3Start.eta_continuous h.facts.gen
  have h1 : (sg w T c).start = N42_1StageCurve.rawSegment (N78_Kmv.stageOf w c, T) 0 := N4_3Rep.start_ofRaw _
  refine Eq.trans ?_ (h1.trans ?_)
  · rfl
  · show IGBlueprint.pt (StageLaw.creg (N78_Kmv.stageOf w c).η ((T : ℝ) * (0 : ℝ)).toNNReal) = _
    rw [StageLaw.creg_eq hc, mul_zero, Real.toNNReal_zero, N4_1.eta_zero h.facts.gen]

/-- The heights `0` between `-λ` and `λ`. -/
def p1 : Ps where
  a := lm4
  b := lm4
  X := {0}
  ht := fun _ => 0
  d := lm4
  ha := lm4_pos
  hb := lm4_pos
  hd := lm4_pos
  hX x hx := by rw [mem_singleton_iff] at hx; subst hx; exact ⟨neg_lt_zero.2 lm4_pos, lm4_pos⟩
  near x hx := by rw [mem_singleton_iff] at hx; subst hx; have := lm4_pos; constructor <;> linarith
  n1 x hx := Or.inr (Or.inl (zero_sub _))
  n2 x hx := Or.inr (Or.inr (zero_add _))
  jump x hx y hy h := by
    rw [mem_singleton_iff] at hx hy; subst hx; subst hy
    have := lm4_pos
    rcases h with h | h <;> linarith

/-- The heights of the two-valued set. -/
def p2 : Ps := Ps.ofPm P460.p0

theorem p1_max : max p1.a p1.b = lm4 := max_self _
theorem p2_max : max p2.a p2.b = 2 * lm4 := max_self _

/-- **The trees have no islands.** -/
theorem tree_ni {p : Ps} {t : Ty} (ht : p.Vt t) : ∀ᵐ ω ∂(Ts p t).P, NI H (rgn (tA p t) (tF p t) ω) := by
  have h := Ts_ok ht
  have hpr := fun ν => (h ν).prob
  have h1 : ∀ᵐ ω ∂(Ts p t).P, ∀ ν, NI H (((Ts p t).S ν).reg (ω ν)) := ae_all_iff.2 fun ν =>
    (measurePreserving_eval_infinitePi (fun ν => ((Ts p t).S ν).law) ν).quasiMeasurePreserving.ae (Ts_ni ht ν)
  filter_upwards [h1, (Ts_typed ht).full h] with ω a b
  have hr : rgn (tA p t) (tF p t) ω = (Ts p t).rg (Typed.Nf p (tyT p t) 0) ω := by
    ext z; simp only [rgn, cel, Tr.rg, mem_iUnion, mem_ofPred_eq, exists_prop]; rfl
  rw [hr]; exact h.ni b a

/-- The type and the shift of the trees in the pockets, with the values. -/
def kt : Option Ix → Ix × Fin 3 → Ty
  | none => fun i => match i.1.1 with
    | .right => ⟨.B1, 0⟩
    | .left => if i.2 = 1 then ⟨.P, lm4⟩ else ⟨.A1, 0⟩
  | some (.left, _) => fun _ => ⟨.B2, 0⟩
  | some (.right, _) => fun _ => ⟨.A1, 0⟩

def ks : Option Ix → Ix × Fin 3 → ℝ
  | none => fun i => match i.1.1 with
    | .right => -lm4
    | .left => if i.2 = 1 then -lm4 else lm4
  | some (.left, _) => fun _ => -lm4
  | some (.right, _) => fun _ => lm4

/-- The pockets of the extra line, in the domain which remains. -/
def lA : Option Ix → Ix × Fin 3 → Set Curve
  | none => eA
  | some _ => cA ((.left, 0), 0)
def lF : Option Ix → Ix × Fin 3 → Curve → ℂ → ℂ
  | none => eF
  | some _ => fun _ _ z => z
def lu : Option Ix → Ix × Fin 3 → ℂ → ℝ
  | none => eu
  | some i => fun _ => bu (some i)

theorem two_meas (a b : ℝ) : Measurable (two a b) := by
  unfold two; exact ((Complex.measurable_arg.const_mul _).add_const _)

theorem two_abs {a b B : ℝ} (ha : |a| ≤ B) (hb : |b| ≤ B) {z : ℂ} (hz : z ∈ H) : |two a b z| ≤ B :=
  abs_le.2 (two_mem hz (abs_le.1 ha) (abs_le.1 hb))

theorem line_cut (i : Option Ix) : Cut (chordal 4 we) (lA i) (lF i) (lu i) (bu i) Real.pi := by
  have := ch_prob we_legal
  rcases i with _ | i
  · exact edge_cut
  · refine const_cut _ ?_ ?_
    · obtain ⟨s, n⟩ := i; rcases s <;> exact two_meas _ _
    · intro z hz
      exact (base_cls 0).bu (some i) z hz

theorem kt_vt (i : Option Ix) (k : Ix × Fin 3) : p1.Vt (kt i k) := by
  have h0 : (0 : ℝ) ∈ p1.X := rfl
  rcases i with _ | ⟨s, n⟩
  · obtain ⟨⟨s, n⟩, k⟩ := k
    rcases s with _ | _
    · unfold kt; simp only
      split_ifs
      · exact Or.inr ⟨rfl, Or.inr rfl⟩
      · exact Or.inl h0
    · exact Or.inl h0
  · rcases s with _ | _ <;> exact Or.inl h0

theorem two_shift (a b c : ℝ) (z : ℂ) : two (a + c) (b + c) z = two a b z + c := by unfold two; ring

theorem kt_data (i : Option Ix) (k : Ix × Fin 3) (z : ℂ) :
    lu i k z = two (p1.yl (kt i k)).1 (p1.yl (kt i k)).2 z + ks i k := by
  have h1 := lm_pi
  rw [← two_shift]
  have e : ∀ {a b a' b' : ℝ}, a = a' → b = b' → two a b z = two a' b' z := by rintro _ _ _ _ rfl rfl; rfl
  rcases i with _ | ⟨s, n⟩
  · obtain ⟨⟨s, n⟩, k⟩ := k
    rcases s with _ | _
    · show (if k = 1 then fun _ => (0 : ℝ) else two (Real.pi / 2) 0) z = _
      unfold kt ks; simp only
      split_ifs with h
      · show (0 : ℝ) = two (lm4 + -lm4) (lm4 + -lm4) z
        unfold two; simp
      · refine e ?_ ?_
        · show _ = 0 + lm4; rw [h1]; ring
        · show _ = (0 - lm4) + lm4; ring
    · refine e ?_ ?_
      · show _ = (0 - lm4) + -lm4; rw [h1]; ring
      · show _ = 0 + -lm4; rw [h1]; ring
  · rcases s with _ | _
    · refine e ?_ ?_
      · show _ = (0 + lm4) + -lm4; ring
      · show _ = 0 + -lm4; rw [h1]; ring
    · refine e ?_ ?_
      · show _ = 0 + lm4; rw [h1]; ring
      · show _ = (0 - lm4) + lm4; ring

/-- The first index, the spaces and the laws. -/
abbrev J1 := Σ _ : Option Ix, Ix × Fin 3
abbrev J2 := Σ _ : J1, Nd
abbrev J3 := Σ _ : J2, Nd
abbrev X1 := Curve × (Option Ix → Curve)
abbrev X2 := X1 × (J1 → Om)
abbrev X3 := X2 × (J2 → Om)

/-- The value of a cell. -/
def lab (q : J2) : ℝ := (tyT p1 (kt q.1.1 q.1.2) q.2).x + ks q.1.1 q.1.2

theorem ks_abs (i : Option Ix) (k : Ix × Fin 3) : |ks i k| ≤ lm4 := by
  have h := lm4_pos
  have h1 : |-lm4| ≤ lm4 := by rw [abs_neg, abs_of_pos h]
  have h2 : |lm4| ≤ lm4 := (abs_of_pos h).le
  rcases i with _ | ⟨s, n⟩
  · obtain ⟨⟨s, n⟩, k⟩ := k
    rcases s with _ | _
    · unfold ks; simp only; split_ifs <;> assumption
    · exact h1
  · rcases s with _ | _
    · exact h1
    · exact h2

theorem ty_abs {t : Ty} (ht : p1.Vt t) (ν : Nd) : |(tyT p1 t ν).x| ≤ lm4 := by
  have := Ps.X_mem ((tyT_vt ht ν).imp id fun h => h.2)
  exact abs_le.2 this

theorem lab_abs (q : J2) : |lab q| ≤ 2 * lm4 :=
  (abs_add_le _ _).trans (by linarith [ty_abs (kt_vt q.1.1 q.1.2) q.2, ks_abs q.1.1 q.1.2])

theorem tree_shift (i : Option Ix) (k : Ix × Fin 3) :
    Cut (Ts p1 (kt i k)).P (tA p1 (kt i k)) (tF p1 (kt i k)) (fun ν _ => lab ⟨⟨i, k⟩, ν⟩) (lu i k) Real.pi := by
  have e : Real.pi = 2 * lm4 := by rw [lm_pi]; ring
  refine (tree_cut (kt_vt i k)).shift (ks i k) (fun _ _ => rfl) (kt_data i k) (fun ν z _ => ?_) fun z hz => ?_
  · rw [e]; exact lab_abs _
  · exact (line_cut i).bu k z hz

/-- The laws. -/
def m1 : Measure X1 := (chordal 4 w1).prod (Measure.infinitePi fun _ => chordal 4 we)
def m2 : Measure X2 := m1.prod (Measure.infinitePi fun j : J1 => (Ts p1 (kt j.1 j.2)).P)
def ft (q : J2) : Ty := ⟨.P, lab q⟩
def m3 : Measure X3 := m2.prod (Measure.infinitePi fun q : J2 => (Ts p2 (ft q)).P)

theorem ft_vt (q : J2) : p2.Vt (ft q) := by
  have h := abs_le.1 (lab_abs q)
  rcases h.1.eq_or_lt with h1 | h1
  · exact Or.inr ⟨rfl, Or.inl h1.symm⟩
  · rcases h.2.eq_or_lt with h2 | h2
    · exact Or.inr ⟨rfl, Or.inr h2⟩
    · exact Or.inl ⟨h1, h2⟩

instance pr0 : IsProbabilityMeasure (chordal 4 w1) := ch_prob w1_legal
instance pre : IsProbabilityMeasure (chordal 4 we) := ch_prob we_legal
instance prk (i : Option Ix) (k : Ix × Fin 3) : IsProbabilityMeasure (Ts p1 (kt i k)).P := (Ts_ok (kt_vt i k)).prob
instance prf (q : J2) : IsProbabilityMeasure (Ts p2 (ft q)).P := (Ts_ok (ft_vt q)).prob
instance pr1 : IsProbabilityMeasure m1 := by unfold m1; infer_instance
instance pr2 : IsProbabilityMeasure m2 := by unfold m2; infer_instance
instance pr3 : IsProbabilityMeasure m3 := by unfold m3; infer_instance

/-- The cells after the extra line. -/
def A1 (T : ℝ≥0) : J1 → Set X1 := gA (bA T) lA
def F1 (T : ℝ≥0) : J1 → X1 → ℂ → ℂ := gF (bF T) lF
/-- **The cells of the head and its loops.** -/
def A2 (T : ℝ≥0) : J2 → Set X2 := gA (A1 T) fun j => tA p1 (kt j.1 j.2)
def F2 (T : ℝ≥0) : J2 → X2 → ℂ → ℂ := gF (F1 T) fun j => tF p1 (kt j.1 j.2)
/-- All loops. -/
def A3 (T : ℝ≥0) : J3 → Set X3 := gA (A2 T) fun q => tA p2 (ft q)
def F3 (T : ℝ≥0) : J3 → X3 → ℂ → ℂ := gF (F2 T) fun q => tF p2 (ft q)
def lab3 (q : J3) : ℝ := (tyT p2 (ft q.1) q.2).x

variable {T : ℝ≥0} (h0 : 0 < T) (hG : ∀ᵐ c ∂chordal 4 w1, c ∈ Gc T)
include h0 hG

theorem cut1 : Cut m1 (A1 T) (F1 T) (fun j => lu j.1 j.2) (fun _ => 0) Real.pi :=
  (base_cut h0 hG).glue line_cut

theorem kcut : Cut m2 (A2 T) (F2 T) (fun q _ => lab q) (fun _ => 0) Real.pi :=
  (cut1 h0 hG).glue (ν := fun j : J1 => (Ts p1 (kt j.1 j.2)).P) fun j => tree_shift j.1 j.2

omit h0 hG in
theorem fill_cut (q : J2) : Cut (Ts p2 (ft q)).P (tA p2 (ft q)) (tF p2 (ft q)) (fun ν _ => (tyT p2 (ft q) ν).x) (fun _ => lab q) Real.pi := by
  have e : max p2.a p2.b = Real.pi := by rw [p2_max, lm_pi]; ring
  have h := tree_cut (ft_vt q)
  rw [e] at h
  exact h.congr0 measurable_const fun z _ => by show lab q = two (lab q) (lab q) z; unfold two; simp

theorem fcut : Cut m3 (A3 T) (F3 T) (fun q _ => lab3 q) (fun _ => 0) Real.pi :=
  (kcut h0 hG).glue (ν := fun q : J2 => (Ts p2 (ft q)).P) fill_cut

omit h0 hG in
theorem ae_fst1 {q : Curve → Prop} (h : ∀ᵐ c ∂chordal 4 w1, q c) : ∀ᵐ x ∂m1, q x.1 :=
  Measure.quasiMeasurePreserving_fst.ae h
omit h0 hG in
theorem ae_snd1 {q : Option Ix → Curve → Prop} (h : ∀ i, ∀ᵐ c ∂chordal 4 we, q i c) : ∀ᵐ x ∂m1, ∀ i, q i (x.2 i) :=
  Measure.quasiMeasurePreserving_snd.ae (ae_all_iff.2 fun i =>
    (measurePreserving_eval_infinitePi (fun _ : Option Ix => chordal 4 we) i).quasiMeasurePreserving.ae (h i))
omit h0 hG in
theorem ae_fst2 {q : X1 → Prop} (h : ∀ᵐ c ∂m1, q c) : ∀ᵐ x ∂m2, q x.1 := Measure.quasiMeasurePreserving_fst.ae h
omit h0 hG in
theorem ae_snd2 {q : J1 → Om → Prop} (h : ∀ j : J1, ∀ᵐ c ∂(Ts p1 (kt j.1 j.2)).P, q j c) : ∀ᵐ x ∂m2, ∀ j, q j (x.2 j) :=
  Measure.quasiMeasurePreserving_snd.ae (ae_all_iff.2 fun j =>
    (measurePreserving_eval_infinitePi (fun j : J1 => (Ts p1 (kt j.1 j.2)).P) j).quasiMeasurePreserving.ae (h j))
omit h0 hG in
theorem ae_fst3 {q : X2 → Prop} (h : ∀ᵐ c ∂m2, q c) : ∀ᵐ x ∂m3, q x.1 := Measure.quasiMeasurePreserving_fst.ae h
omit h0 hG in
theorem ae_snd3 {q : J2 → Om → Prop} (h : ∀ j : J2, ∀ᵐ c ∂(Ts p2 (ft j)).P, q j c) : ∀ᵐ x ∂m3, ∀ j, q j (x.2 j) :=
  Measure.quasiMeasurePreserving_snd.ae (ae_all_iff.2 fun j =>
    (measurePreserving_eval_infinitePi (fun j : J2 => (Ts p2 (ft j)).P) j).quasiMeasurePreserving.ae (h j))

omit h0 in
theorem base_ni : ∀ᵐ c ∂chordal 4 w1, NI H (rgn (bA T) (bF T) c) := by
  filter_upwards [hG, ae_nice w1_legal, kw_all w1_legal, ch_good w1_legal] with c h1 h2 h3 h4
  rw [base_reg h2.toWhole h1 h3]
  exact ni_curve (sg_run0 h2.toWhole T)

omit h0 hG in
theorem edge_ni : ∀ᵐ c ∂chordal 4 we, NI H (rgn eA eF c) := by
  filter_upwards [kw_all we_legal, ch_good we_legal] with c h3 h4
  rw [edge_reg h3]
  exact ni_curve h4.2.1

theorem f_ni : ∀ᵐ x ∂m3, NI H (rgn (A3 T) (F3 T) x) := by
  have h1 : ∀ᵐ x ∂m1, NI H (rgn (A1 T) (F1 T) x) := by
    filter_upwards [ae_fst1 (base_ni hG), ae_snd1 (q := fun i c => NI H (rgn (lA i) (lF i) c)) fun i => by
      rcases i with _ | i
      · exact edge_ni
      · exact ae_of_all _ fun c => by
          show NI H (rgn (cA _) (fun _ _ z => z) c)
          rw [const_rgn]; exact ni_self H] with x a b
    exact glue_ni (base_cls T) (fun i => (line_cut i).toCls) a fun i _ => b i
  have h2 : ∀ᵐ x ∂m2, NI H (rgn (A2 T) (F2 T) x) := by
    filter_upwards [ae_fst2 h1, ae_snd2 fun j => tree_ni (kt_vt j.1 j.2)] with x a b
    exact glue_ni (cut1 h0 hG).toCls (fun j => (tree_shift j.1 j.2).toCls) a fun i _ => b i
  filter_upwards [ae_fst3 h2, ae_snd3 fun j => tree_ni (ft_vt j)] with x a b
  exact glue_ni (kcut h0 hG).toCls (fun j => (fill_cut j).toCls) a fun i _ => b i

/-- **All cells together are a two-valued region.** -/
theorem frgn : Rgn m3 (2 * lm4) (2 * lm4) (rgn (A3 T) (F3 T)) (val (A3 T) (F3 T) fun q _ => lab3 q) := by
  refine (fcut h0 hG).rgn (fun q ⟨x, hx⟩ => ?_) (f_ni h0 hG)
  exact (tA_leaf hx.2).2

end CriticalFK.P464
