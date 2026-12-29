import CriticalFK.P25JoTr
import CriticalFK.P25JoSpl
import CriticalFK.P25JoXY
import CriticalFK.P210Contact

/-! P25, Jordan cells: a tree for the values `-2λ` and `2λ`, in which the second line of every pocket
starts from the arc of the first line. After two steps on the same side the standard tree begins anew. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P25
attribute [-instance] IGBlueprint.curveTopology

/-- The two values of the loops. -/
def p4 : Pm := ⟨2 * lm4, 2 * lm4, by have := lm4_pos; linarith, by have := lm4_pos; linarith,
  by have := lm4_pos; linarith⟩

theorem p4_ht {x : ℝ} (h1 : -lm4 ≤ x) (h2 : x ≤ lm4) : p4.ht x = x := by
  show max (lm4 - 2 * lm4) (min x (2 * lm4 - lm4)) = x
  rw [min_eq_left (by linarith), max_eq_right (by linarith)]

theorem p4_ht0 : p4.ht 0 = 0 := p4_ht (by have := lm4_pos; linarith) lm4_pos.le
theorem p4_htl : p4.ht (-lm4) = -lm4 := p4_ht le_rfl (by have := lm4_pos; linarith)
theorem p4_htr : p4.ht lm4 = lm4 := p4_ht (by have := lm4_pos; linarith) le_rfl

/-- The type of the first pockets. -/
def t1 : Side → Ty
  | .left => ⟨.B2, -lm4⟩
  | .right => ⟨.A1, lm4⟩

def ty1 : Nd → Ty
  | [] => ⟨.P, 0⟩
  | [i] => t1 i.1
  | i :: j :: ν => p4.nx (ty1 (j :: ν)) i.1

def T1 : Tr := ⟨fun ν => p4.St (ty1 ν), (0, 0)⟩

theorem t1_nl (s : Side) : ¬ p4.Leaf (t1 s) := by
  rcases s with _ | _ <;> exact fun h => nomatch h.1

theorem p0_nl : ¬ p4.Leaf ⟨.P, 0⟩ := fun hl => by
  have h2 := p4.ha
  have h3 := p4.hb
  rcases hl.2 with h | h
  · have : (0 : ℝ) = -p4.a := h
    linarith
  · have : (0 : ℝ) = p4.b := h
    linarith

theorem ty1_vt : ∀ ν, p4.Vt (ty1 ν)
  | [] => ty0_vt p4 []
  | [i] => by
    have h := lm4_pos
    have key : ∀ x : ℝ, -(2 * lm4) < x → x < 2 * lm4 → x ∈ Icc (-p4.a) p4.b ∧ x ∈ Ioo (-p4.a) p4.b :=
      fun x h1 h2 => ⟨⟨h1.le, h2.le⟩, ⟨h1, h2⟩⟩
    show p4.Vt (t1 i.1)
    rcases i.1 with _ | _
    · have := key (-lm4) (by linarith) (by linarith); exact ⟨this.1, fun _ => this.2⟩
    · have := key lm4 (by linarith) (by linarith); exact ⟨this.1, fun _ => this.2⟩
  | i :: j :: ν => (ty1_vt (j :: ν)).nx _

theorem t1_yl (s : Side) : p4.yl (t1 s) = if s = .left then (0, -lm4) else (lm4, 0) := by
  rcases s with _ | _
  · show (p4.ht (-lm4) + lm4, -lm4) = _
    rw [p4_htl]; simp
  · show (lm4, p4.ht lm4 - lm4) = _
    rw [p4_htr]; simp

theorem T1_vl : ∀ ν, T1.vl ν = p4.yl (ty1 ν)
  | [] => rfl
  | [i] => by
    show (p4.St ⟨.P, 0⟩).lr i = p4.yl (t1 i.1)
    rw [St_root p4_ht0, t1_yl]
    show (if i.1 = .left then ((0 : ℝ), (0 : ℝ) - 1 * lm4) else ((0 : ℝ) + 1 * lm4, (0 : ℝ))) = _
    simp
  | i :: j :: ν => Pm.St_lr (ty1 (j :: ν)) i

theorem T1_ok : T1.Ok (max p4.a p4.b) := fun ν => by rw [T1_vl]; exact Pm.St_ok (ty1_vt ν)

theorem T1_gt : Gt T1 p4 ty1 (max p4.a p4.b) where
  ty := ⟨fun _ _ => rfl, fun ν _ => ty1_vt ν, fun ν hν i => by
    obtain ⟨j, μ, rfl⟩ := List.exists_cons_of_ne_nil hν
    rfl, fun ν _ => T1_vl ν⟩
  ok := T1_ok
  x0 := rfl
  ni := fun ν => Pm.St_ni (ty1_vt ν)
  rt := St_root p4_ht0

/-- After two steps on the same side the standard tree begins. -/
theorem ty1_app {i j : Ix} (hij : j.1 = i.1) : ∀ l : Nd, ty1 (l ++ [j, i]) = ty0 p4 l
  | [] => by
    show p4.nx (t1 i.1) j.1 = ⟨.P, 0⟩
    unfold Pm.nx
    rw [ite_eq_right (t1_nl _), hij]
    rcases i.1 with _ | _
    · show (⟨.P, p4.ht (-lm4) + lm4⟩ : Ty) = _
      rw [p4_htl]; simp
    · show (⟨.P, p4.ht lm4 - lm4⟩ : Ty) = _
      rw [p4_htr]; simp
  | [a] => by
    show p4.nx (ty1 ([] ++ [j, i])) a.1 = _
    rw [ty1_app hij []]; rfl
  | a :: b :: l => by
    show p4.nx (ty1 ((b :: l) ++ [j, i])) a.1 = _
    rw [ty1_app hij (b :: l)]; rfl

theorem T1_app {i j : Ix} (hij : j.1 = i.1) (l : Nd) : T1.S (l ++ [j, i]) = (T0 p4).S l := by
  show p4.St _ = p4.St _
  rw [ty1_app hij]

theorem Nf1_app {i j : Ix} (hij : j.1 = i.1) (l : Nd) :
    l ++ [j, i] ∈ Typed.Nf p4 ty1 ↔ l ∈ Typed.Nf p4 (ty0 p4) := by
  show ¬ (_ ∧ _) ↔ ¬ (_ ∧ _)
  rw [ty1_app hij, not_iff_not]
  refine and_congr_left fun h => ⟨fun _ => ?_, fun _ => by simp⟩
  rintro rfl; exact p0_nl h

theorem Nf1_tl (i j : Ix) : Tr.tl (Typed.Nf p4 ty1) [j, i] :=
  ⟨⟨trivial, fun h => h.1 rfl⟩, fun h => t1_nl _ h.2⟩

/-- The second line. -/
theorem T1_two (i : Ix) : T1.S [i] = std (p4.yl (t1 i.1)) (p4.ht (t1 i.1).x) (-1) := by
  show p4.St (t1 i.1) = _
  unfold Pm.St
  rw [ite_eq_right (t1_nl _)]
  rcases i.1 with _ | _ <;> rfl

theorem T1_law (i : Ix) : (T1.S [i]).law = if i.1 = .left then ln 0 (-1) else ln (-1) 0 := by
  have h := lm4_pos.ne'
  rw [T1_two]
  show ln (wl _ _ _) (wr _ _ _) = _
  rw [t1_yl]
  rcases i.1 with _ | _
  · rw [show (t1 .left).x = -lm4 from rfl, p4_htl]
    simp only [if_true, wl, wr]
    congr 1
    · field_simp; ring
    · field_simp; ring
  · rw [show (t1 .right).x = lm4 from rfl, p4_htr]
    simp only [reduceCtorEq, if_false, wl, wr]
    congr 1
    · field_simp; ring
    · field_simp; ring

/-- The properties of the second line. -/
theorem T1_line (i : Ix) : ∀ᵐ c ∂(T1.S [i]).law,
    N5_3Fin.Good c ∧ Disjoint c.realTrace i.1.ray ∧ P210.Near c i.1.opp := by
  rw [T1_law]
  have h0 : (-2 : ℝ) < 0 := by norm_num
  have h1 : (-2 : ℝ) < -1 := by norm_num
  rcases i.1 with _ | _
  · rw [ite_eq_left rfl]
    filter_upwards [P431.ae_good (N7_1.legal_adj h0 h1), P210.side_miss h0 h1 .left rfl,
      P210.near_adj h0 h1 .right (by show (-1 : ℝ) < 0; norm_num)] with c a1 a2 a3
    exact ⟨a1.2, a2, a3 (good_chord a1.1)⟩
  · rw [ite_eq_right (by simp)]
    filter_upwards [P431.ae_good (N7_1.legal_adj h1 h0), P210.side_miss h1 h0 .right rfl,
      P210.near_adj h1 h0 .left (by show (-1 : ℝ) < 0; norm_num)] with c a1 a2 a3
    exact ⟨a1.2, a2, a3 (good_chord a1.1)⟩

/-- The first line. -/
theorem T1_root : T1.S [] = std (0, 0) 0 1 := St_root p4_ht0

theorem T1_rlaw : (T1.S []).law = chordal 4 P431.trunk := by
  rw [T1_root]
  show ln (wl _ _ _) (wr _ _ _) = _
  rw [wl0, wr0]

theorem T1_eval (ν : Nd) {q : Curve → Prop} (h : ∀ᵐ c ∂(T1.S ν).law, q c) : ∀ᵐ ω ∂T1.P, q (ω ν) := by
  have hpr := fun ν => (T1_ok ν).prob
  exact (measurePreserving_eval_infinitePi (fun ν => (T1.S ν).law) ν).quasiMeasurePreserving.ae h

/-- The second line is on the far side of a point with positive probability. -/
theorem T1_far (i : Ix) {w : ℂ} (hw : w ∈ H) :
    0 < (T1.S [i]).law {c | ∃ n, c ∈ (T1.S [i]).ok (i.1.opp, n) ∧ w ∈ V ((T1.S [i]).kid (i.1.opp, n) c)} := by
  have hS := T1_ok [i]
  refine pos_iff_ne_zero.2 fun h0 => ?_
  obtain ⟨-, h1⟩ := mean_pt hS hw
  have h2 : ∀ᵐ c ∂(T1.S [i]).law, (T1.S [i]).M c w = 0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0, hS.val, hS.hit w hw] with c a1 a2 a3
    simp only [Spl.reg, mem_iUnion] at a3
    obtain ⟨⟨s, n⟩, a4, v, hv, rfl⟩ := a3
    rw [a2 _ a4 v hv]
    have hs : s = i.1 := by
      by_contra hne
      have : s = i.1.opp := by
        revert hne; rcases s with _ | _ <;> rcases i.1 with _ | _ <;> intro hne <;> first | rfl | exact absurd rfl hne
      subst this
      exact a1 ⟨n, a4, v, hv, rfl⟩
    have e : (T1.S [i]).lr (s, n) = (0, 0) := by
      have := T1_vl ((s, n) :: [i])
      rw [show ty1 ((s, n) :: [i]) = ⟨.P, 0⟩ from ty1_app (i := i) (j := (s, n)) hs []] at this
      exact this
    rw [e]; simp [two]
  rw [integral_congr_ae h2, integral_zero, T1_vl, show ty1 [i] = t1 i.1 from rfl, t1_yl] at h1
  have ha := arg_mem hw
  have hp := Real.pi_pos
  have hl := lm4_pos
  rcases hi : i.1 with _ | _
  · rw [hi] at h1; simp only [if_true, two] at h1
    have h3 : w.arg / Real.pi < 1 := (div_lt_one hp).2 ha.2
    rw [show (0 - -lm4) / Real.pi * w.arg = lm4 * (w.arg / Real.pi) by ring] at h1
    nlinarith
  · rw [hi] at h1; simp only [reduceCtorEq, if_false, two] at h1
    have h3 : 0 < w.arg / Real.pi := div_pos ha.1 hp
    rw [show (lm4 - 0) / Real.pi * w.arg = lm4 * (w.arg / Real.pi) by ring] at h1
    nlinarith

end CriticalFK.P25
