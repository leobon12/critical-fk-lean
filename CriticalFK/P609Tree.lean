import CriticalFK.P460Law
import CriticalFK.S44DefsNest
import CriticalFK.P609Dil

/-! P609: the tree of level lines of S44, continued in the disks of value 0 by the tree of P25 for the two values
`-2λ`, `2λ`. States of the nodes, splittings, and: the final cells fill the half-plane. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P609
open CriticalFK.P25 CriticalFK.P25.Tr CriticalFK.P460

/-- The kinds of nodes: the whole surface, a bead on the side `s` (`e`: of even level), a cell with a type of P25. -/
inductive Kn | root | bd (s : Side) (e : Bool) | old (t : Ty)

/-- `ℓ = λ` times the sign of the side. -/
def ls (s : Side) : ℝ := s.sign * lm4

/-- The value on the disk in a bead. -/
def cv (s : Side) (e : Bool) : ℝ := if e then s.sign * (2 * lm4) else 0

/-- The orientation of the line in a bead. -/
def og (e : Bool) : ℝ := if e then 1 else -1

namespace Kn

/-- The boundary values. -/
def val : Kn → ℝ × ℝ
  | root => (0, 0)
  | bd s e => (s.select (cv s e) (ls s), s.select (ls s) (cv s e))
  | old t => p0.yl t

/-- The splitting. -/
def spl : Kn → Spl
  | root => std (0, 0) 0 1
  | bd s e => std (val (bd s e)) (ls s) (og e)
  | old t => p0.St t

/-- The kind of a child. -/
def nxt : Kn → Side → Kn
  | root, t => bd t false
  | bd s e, t => if t = s then old ⟨.P, cv s e⟩ else bd s (!e)
  | old t, s => old (p0.nx t s)

/-- The possible kinds. -/
def Vk : Kn → Prop
  | old t => p0.Vt t
  | _ => True

/-- Final cells. -/
def Lf : Kn → Prop
  | old t => p0.Leaf t
  | _ => False

end Kn
open Kn

theorem ls_l : ls .left = -lm4 := by simp [ls, Side.sign]
theorem ls_r : ls .right = lm4 := by simp [ls, Side.sign]
theorem cv_f (s : Side) : cv s false = 0 := by simp [cv]
theorem cv_lt : cv .left true = -(2 * lm4) := by simp [cv, Side.sign]
theorem cv_rt : cv .right true = 2 * lm4 := by simp [cv, Side.sign]
theorem sel_l {α : Type} (a b : α) : Side.select .left a b = a := rfl
theorem sel_r {α : Type} (a b : α) : Side.select .right a b = b := rfl
theorem og_t : og true = 1 := rfl
theorem og_f : og false = -1 := by simp [og]

theorem bd_fits (s : Side) (e : Bool) : Fits (val (bd s e)) (ls s) (og e) := by
  have := lm4_pos
  rcases s <;> rcases e <;> refine ⟨?_, ?_, ?_⟩ <;>
    simp only [val, ls_l, ls_r, cv_f, cv_lt, cv_rt, og_t, og_f, sel_l, sel_r] <;> first | linarith | norm_num

theorem root_fits : Fits (0, 0) 0 1 := by
  have := lm4_pos
  exact ⟨Or.inl rfl, by simpa using this, by simpa using this⟩

theorem bnd : max p0.a p0.b = 2 * lm4 := max_self _

theorem cv_vt (s : Side) (e : Bool) : p0.Vt ⟨.P, cv s e⟩ := by
  have := lm4_pos
  refine ⟨?_, fun h => absurd rfl h⟩
  show cv s e ∈ Icc (-(2 * lm4)) (2 * lm4)
  rcases s <;> rcases e <;> simp only [cv_f, cv_lt, cv_rt] <;> constructor <;> linarith

theorem Vk.nxt {k : Kn} (h : k.Vk) (s : Side) : (k.nxt s).Vk := by
  rcases k with _ | ⟨t, e⟩ | t
  · trivial
  · show Vk (if s = t then _ else _)
    split_ifs
    · exact cv_vt t e
    · trivial
  · exact Pm.Vt.nx h s

theorem spl_ok {k : Kn} (h : k.Vk) : k.spl.Ok k.val (2 * lm4) := by
  have hl := lm4_pos
  have ha : ∀ x : ℝ, -(2 * lm4) ≤ x → x ≤ 2 * lm4 → |x| ≤ 2 * lm4 := fun x h1 h2 => abs_le.2 ⟨h1, h2⟩
  rcases k with _ | ⟨s, e⟩ | t
  · exact std_ok root_fits ⟨ha _ (by simp; linarith) (by simp; linarith), ha _ (by simp; linarith) (by simp; linarith)⟩
      ⟨ha _ (by linarith) (by linarith), ha _ (by linarith) (by linarith)⟩
  · refine std_ok (bd_fits s e) ?_ ?_ <;> rcases s <;> rcases e <;>
      simp only [val, ls_l, ls_r, cv_f, cv_lt, cv_rt, og_t, og_f, sel_l, sel_r] <;>
      exact ⟨ha _ (by linarith) (by linarith), ha _ (by linarith) (by linarith)⟩
  · have := Pm.St_ok h
    rwa [bnd] at this

theorem spl_lr (k : Kn) (i : Ix) : k.spl.lr i = (k.nxt i.1).val := by
  rcases k with _ | ⟨s, e⟩ | t
  · obtain ⟨s, i⟩ := i
    rcases s <;> simp [spl, std, val, nxt, ls_l, ls_r, cv_f, Side.select]
  · obtain ⟨u, i⟩ := i
    rcases s <;> rcases e <;> rcases u <;>
      simp only [spl, std, val, nxt, ls_l, ls_r, cv_f, cv_lt, cv_rt, og_t, og_f, sel_l, sel_r, Pm.yl, reduceCtorEq,
        ite_true, ite_false, Bool.not_true, Bool.not_false] <;> refine Prod.ext ?_ ?_ <;> simp only [] <;> ring
  · exact Pm.St_lr t i

theorem spl_ni {k : Kn} (h : k.Vk) : ∀ᵐ c ∂k.spl.law, NI H (k.spl.reg c) := by
  rcases k with _ | ⟨s, e⟩ | t
  · exact std_ni root_fits
  · exact std_ni (bd_fits s e)
  · exact Pm.St_ni h

/-! ## The tree -/

/-- The kind of a node of the tree which begins with the kind `k`. -/
def sta (k : Kn) : Nd → Kn
  | [] => k
  | i :: ν => (sta k ν).nxt i.1

/-- Dilations of the charts. -/
abbrev Dl := Nd → Ix → ℝ
def Dp (δ : Dl) : Prop := ∀ ν i, 0 < δ ν i

/-- The tree which begins with the kind `k`, with the dilations `δ`. -/
def TK (k : Kn) (δ : Dl) : Tr := ⟨fun ν => dls (sta k ν).spl (δ ν), k.val⟩

theorem sta_app (k : Kn) (ν : Nd) : ∀ μ : Nd, sta k (μ ++ ν) = sta (sta k ν) μ
  | [] => rfl
  | i :: μ => by show (sta k (μ ++ ν)).nxt i.1 = _; rw [sta_app k ν μ]; rfl

theorem sta_vk {k : Kn} (h : k.Vk) : ∀ ν, (sta k ν).Vk
  | [] => h
  | i :: ν => Vk.nxt (sta_vk h ν) i.1

variable {δ : Dl}

theorem TK_vl (k : Kn) (δ : Dl) : ∀ ν, (TK k δ).vl ν = (sta k ν).val
  | [] => rfl
  | i :: ν => spl_lr (sta k ν) i

theorem TK_ok {k : Kn} (h : k.Vk) (hδ : Dp δ) : (TK k δ).Ok (2 * lm4) := fun ν => by
  rw [TK_vl]; exact dls_ok (spl_ok (sta_vk h ν)) (hδ ν)

/-- The nodes which are not final. -/
def Nn (k : Kn) : Set Nd := {ν | ¬ (sta k ν).Lf}

/-- The side of a pocket and the angle. -/
theorem step_arg {T : Tr} {B : ℝ} (h : T.Ok B) {z : ℂ} {i : Ix} {ν : Nd} {ω : Om} {x : ℝ × ℝ} {s σ : ℝ}
    {d : Ix → ℝ} (hd : ∀ i, 0 < d i) (hz : T.on z (i :: ν) ω) (e : T.S ν = dls (std x s σ) d) :
    (i.1 = .left → (iv (T.ch (i :: ν) ω) z).arg ≤ (iv (T.ch ν ω) z).arg) ∧
      (i.1 = .right → (iv (T.ch ν ω) z).arg ≤ (iv (T.ch (i :: ν) ω) z).arg) := by
  have h1 := (h.on_cons.1 hz).2.1
  have h2 := h.iv_cons hz
  have h3 := (iv_mem hz.2).1
  rw [e] at h1 h2
  rw [← h2]
  have h4 := std_arg h1 (mul_H (hd i) h3)
  rw [Complex.arg_real_mul _ (hd i)] at h4
  exact h4

/-- The values `-λ`, `λ`: the types of the beads up to a shift. -/
def pl : Pm := ⟨lm4, lm4, lm4_pos, lm4_pos, by linarith⟩

theorem pl_ht (x : ℝ) : pl.ht x = 0 := by
  show max (lm4 - lm4) (min x (lm4 - lm4)) = 0
  rw [sub_self]; exact max_eq_left (min_le_right _ _)

/-- The type of a bead. -/
def bty : Side → Bool → Ty
  | .left, false => ⟨.B2, 0⟩
  | .left, true => ⟨.B1, 0⟩
  | .right, false => ⟨.A1, 0⟩
  | .right, true => ⟨.A2, 0⟩

theorem bty_yl (s : Side) (e : Bool) : (pl.yl (bty s e)).1 + ls s = (val (bd s e)).1 ∧
    (pl.yl (bty s e)).2 + ls s = (val (bd s e)).2 := by
  rcases s <;> rcases e <;>
    simp only [bty, Pm.yl, Pm.v1, Pm.v2, pl_ht, val, ls_l, ls_r, cv_f, cv_lt, cv_rt, sel_l, sel_r] <;>
    constructor <;> ring

theorem bty_vt (s : Side) (e : Bool) : pl.Vt (bty s e) := by
  have := lm4_pos
  have h0 : (0 : ℝ) ∈ Ioo (-pl.a) pl.b := ⟨by show -lm4 < 0; linarith, this⟩
  rcases s <;> rcases e <;> exact ⟨Ioo_subset_Icc_self h0, fun _ => h0⟩

theorem bty_nl (s : Side) (e : Bool) : ¬ pl.Leaf (bty s e) := by
  rcases s <;> rcases e <;> exact fun h => absurd h.1 (by simp [bty])

theorem bty_nx (s : Side) (e : Bool) : bty s (!e) = pl.nx (bty s e) s.opp := by
  unfold Pm.nx
  rw [ite_eq_right (bty_nl s e)]
  rcases s <;> rcases e <;> rfl

theorem reach {k : Kn} (hk : k.Vk) (hδ : Dp δ) {z : ℂ} (hz : z ∈ H) :
    ∀ᵐ ω ∂(TK k δ).P, ∃ ν : Nd, (sta k ν).Lf ∧ (TK k δ).on z ν ω := by
  have h := TK_ok hk hδ
  set T := TK k δ with hT
  filter_upwards [h.conv z, h.ae_on hz] with ω ⟨u, hu⟩ hon
  choose f hf hfz using hon
  have hstep : ∀ n, ∃ i : Ix, f (n + 1) = i :: f n := fun n => by
    rcases e : f (n + 1) with _ | ⟨i, κ⟩
    · have := hf (n + 1); rw [e] at this; simp at this
    · have h1 := hf (n + 1)
      have h2 := hfz (n + 1)
      rw [e] at h1 h2
      have h3 := (h.on_cons.1 h2).1
      exact ⟨i, by rw [h.same_gen (by rw [hf n]; simpa using h1) h3.1 (hfz n).1 h3.2 (hfz n).2]⟩
  choose i hi using hstep
  have hH : ∀ n, iv (T.ch (f n) ω) z ∈ H := fun n => (iv_mem (hfz n).2).1
  have hpi := Real.pi_pos
  by_contra hno
  push Not at hno
  have hno' : ∀ n, ¬ (sta k (f n)).Lf := fun n hn => hno _ hn (hfz n)
  have hst : ∀ n, sta k (f (n + 1)) = (sta k (f n)).nxt (i n).1 := fun n => by rw [hi n]; rfl
  set al : ℕ → ℝ := fun n => (iv (T.ch (f n) ω) z).arg / Real.pi with hal
  have halm : ∀ n, al n ∈ Ioo (0 : ℝ) 1 := fun n =>
    ⟨div_pos (arg_mem (hH _)).1 hpi, (div_lt_one hpi).2 (arg_mem (hH _)).2⟩
  have hval : Tendsto (fun n => two (sta k (f n)).val.1 (sta k (f n)).val.2 (iv (T.ch (f n) ω) z)) atTop (𝓝 u) := by
    refine hu.congr fun n => ?_
    have h1 := h.Un_eq (hfz n)
    rw [hf n] at h1
    rw [h1, ← TK_vl k δ (f n)]
    exact ite_eq_left (hfz n)
  have hdec : ∀ n (x : ℝ × ℝ) (s σ : ℝ), (sta k (f n)).spl = std x s σ →
      ((i n).1 = .left → al (n + 1) ≤ al n) ∧ ((i n).1 = .right → al n ≤ al (n + 1)) := fun n x s σ e => by
    have h1 := hfz (n + 1)
    rw [hi n] at h1
    have h2 := step_arg (T := T) h (hδ (f n)) h1 (by rw [← e]; rfl)
    rw [← hi n] at h2
    exact ⟨fun h3 => div_le_div_of_nonneg_right (h2.1 h3) hpi.le, fun h3 => div_le_div_of_nonneg_right (h2.2 h3) hpi.le⟩
  by_cases hold : ∃ n t, sta k (f n) = old t
  · obtain ⟨n₀, t₀, ht₀⟩ := hold
    have h1 : ∀ m, ∃ t, sta k (f (n₀ + m)) = old t := by
      intro m
      induction m with
      | zero => exact ⟨t₀, ht₀⟩
      | succ m ih =>
        obtain ⟨t, ht⟩ := ih
        exact ⟨_, by rw [← add_assoc, hst, ht]; rfl⟩
    choose t ht using h1
    have hvt : ∀ m, p0.Vt (t m) := fun m => by
      have := sta_vk hk (f (n₀ + m)); rw [ht m] at this; exact this
    have hnl : ∀ m, ¬ p0.Leaf (t m) := fun m hm => hno' (n₀ + m) (by rw [ht m]; exact hm)
    have hspl : ∀ m, (sta k (f (n₀ + m))).spl = std (p0.yl (t m)) (p0.ht (t m).x) (Pm.sg (t m).k) := fun m => by
      rw [ht m]; exact ite_eq_right (hnl m)
    obtain ⟨m, hm⟩ := Pm.ends (p := p0) (t := t) (α := fun m => al (n₀ + m)) (s := fun m => (i (n₀ + m)).1) (u := u)
      (fun m => halm _) hvt (fun m => by
        have h2 := hst (n₀ + m)
        rw [ht m, show n₀ + m + 1 = n₀ + (m + 1) from rfl, ht (m + 1)] at h2
        exact Kn.old.inj h2)
      (fun m _ hs => (hdec (n₀ + m) _ _ _ (hspl m)).1 hs) (fun m _ hs => (hdec (n₀ + m) _ _ _ (hspl m)).2 hs) (by
        have h2 := hval.comp (tendsto_add_atTop_nat n₀)
        refine h2.congr fun m => ?_
        show two (sta k (f (m + n₀))).val.1 (sta k (f (m + n₀))).val.2 (iv (T.ch (f (m + n₀)) ω) z) = _
        rw [add_comm m n₀, ht m]
        show two (p0.yl (t m)).1 (p0.yl (t m)).2 _ = _
        unfold two Pm.uv
        simp only [hal]
        ring)
    exact hnl m hm
  · push Not at hold
    have h1 : ∀ m, ∃ (s : Side) (e : Bool), sta k (f (m + 1)) = Kn.bd s e := fun m => by
      have h2 := hst m
      rcases e0 : sta k (f (m + 1)) with _ | ⟨s, e⟩ | t
      · rw [e0] at h2
        rcases e2 : sta k (f m) with _ | ⟨s, e⟩ | t
        · rw [e2] at h2; exact absurd h2 (by simp [nxt])
        · rw [e2] at h2
          have h3 : root = if (i m).1 = s then old ⟨.P, cv s e⟩ else Kn.bd s (!e) := h2
          split_ifs at h3
        · exact absurd e2 (hold m t)
      · exact ⟨s, e, rfl⟩
      · exact absurd e0 (hold _ t)
    choose s e hse using h1
    have h3 : ∀ m, (i (m + 1)).1 ≠ s m ∧ s (m + 1) = s m ∧ e (m + 1) = !(e m) := fun m => by
      have h2 := hst (m + 1)
      rw [hse m, hse (m + 1)] at h2
      have h4 : Kn.bd (s (m + 1)) (e (m + 1)) = if (i (m + 1)).1 = s m then old ⟨.P, cv (s m) (e m)⟩ else Kn.bd (s m) (!(e m)) := h2
      split_ifs at h4 with h5
      exact ⟨h5, Kn.bd.inj h4⟩
    have hopp : ∀ a b : Side, a ≠ b → a = b.opp := by intro a b; rcases a <;> rcases b <;> simp [Side.opp]
    have hu' : Tendsto (fun m => (two (sta k (f (m + 1))).val.1 (sta k (f (m + 1))).val.2 (iv (T.ch (f (m + 1)) ω) z)) - ls (s 0)) atTop
        (𝓝 (u - ls (s 0))) := (hval.comp (tendsto_add_atTop_nat 1)).sub_const _
    have hs0 : ∀ m, s m = s 0 := fun m => by
      induction m with
      | zero => rfl
      | succ m ih => rw [(h3 m).2.1, ih]
    obtain ⟨m, hm⟩ := Pm.ends (p := pl) (t := fun m => bty (s m) (e m)) (α := fun m => al (m + 1))
      (s := fun m => (i (m + 1)).1) (u := u - ls (s 0)) (fun m => halm _) (fun m => bty_vt _ _)
      (fun m => by
        rw [(h3 m).2.1, (h3 m).2.2, hopp _ _ (h3 m).1]; exact bty_nx _ _)
      (fun m _ hs => (hdec (m + 1) _ _ _ (by rw [hse m]; rfl)).1 hs)
      (fun m _ hs => (hdec (m + 1) _ _ _ (by rw [hse m]; rfl)).2 hs)
      (hu'.congr fun m => by
        rw [hse m, ← (bty_yl (s m) (e m)).1, ← (bty_yl (s m) (e m)).2, hs0 m]
        unfold two Pm.uv
        simp only [hal]
        ring)
    exact bty_nl _ _ hm

/-- The first final node above a point. -/
theorem ae_rg {k : Kn} (hk : k.Vk) (hδ : Dp δ) {z : ℂ} (hz : z ∈ H) : ∀ᵐ ω ∂(TK k δ).P, z ∈ (TK k δ).rg (Nn k) ω := by
  have h := TK_ok hk hδ
  filter_upwards [reach hk hδ hz] with ω ⟨ν, h2, h3⟩
  obtain ⟨κ, h4, h5⟩ : ∃ κ, (TK k δ).bd (Nn k) ω κ ∧ z ∈ V ((TK k δ).ch κ ω) := by
    rcases Typed.first h (A := Nn k) h3 with h4 | h4
    · exact ⟨ν, ⟨⟨h4, fun hn => hn h2⟩, h3.1⟩, h3.2⟩
    · exact h4
  exact mem_iUnion.2 ⟨κ, mem_iUnion.2 ⟨h4, h5⟩⟩

/-- **The final cells fill almost all of the half-plane.** -/
theorem full {k : Kn} (hk : k.Vk) (hδ : Dp δ) : ∀ᵐ ω ∂(TK k δ).P, volume (H \ (TK k δ).rg (Nn k) ω) = 0 := by
  have h := TK_ok hk hδ
  have hP := h.prob
  have hm : MeasurableSet {q : Om × ℂ | q.2 ∈ H → q.2 ∈ (TK k δ).rg (Nn k) q.1} := by
    have e : {q : Om × ℂ | q.2 ∈ H → q.2 ∈ (TK k δ).rg (Nn k) q.1} =
        (Prod.snd ⁻¹' H)ᶜ ∪ {q : Om × ℂ | q.2 ∈ (TK k δ).rg (Nn k) q.1} := by
      ext q; simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage, imp_iff_not_or]
    rw [e]
    exact (measurable_snd QuantumZipper.isOpen_H.measurableSet).compl.union (h.meas_rg _)
  have h1 : ∀ᵐ z : ℂ, ∀ᵐ ω ∂(TK k δ).P, z ∈ H → z ∈ (TK k δ).rg (Nn k) ω := ae_of_all _ fun z => by
    by_cases hz : z ∈ H
    · filter_upwards [ae_rg hk hδ hz] with ω hω _ using hω
    · exact ae_of_all _ fun ω hz' => absurd hz' hz
  have h2 := (Measure.ae_ae_comm (μ := (TK k δ).P) (ν := (volume : Measure ℂ))
    (p := fun ω z => z ∈ H → z ∈ (TK k δ).rg (Nn k) ω) hm).2 h1
  filter_upwards [h2] with ω hω
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hω] with z hz hz' using hz'.2 (hz hz'.1)

end CriticalFK.P609
