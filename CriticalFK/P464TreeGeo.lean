import CriticalFK.P464Kcut
import CriticalFK.P460Kids

/-! P464, `Q13_grid`, 22: the trees in the pockets: each final cell touches the side of the trunk (`TGeo.near`), and a point outside the final cells
is a limit of final cells of either value (`TGeo.cover`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib CriticalFK.P25 CriticalFK.P25.Tr CriticalFK.P201 CriticalFK.P460
open IGBlueprint.Lib.N5_3Fin (shore)
open scoped ENNReal
namespace CriticalFK.P464

/-- The types which come from a side with a constant value. -/
def Gr : Side → Kd → Prop
  | .left, k => k = .A1 ∨ k = .A2
  | .right, k => k = .B1 ∨ k = .B2

variable {p : Ps} {t : Ty} {s : Side}

theorem Gr.nl {k : Kd} {x : ℝ} (h : Gr s k) : ¬ p.Leaf ⟨k, x⟩ := by
  rintro ⟨h1, -⟩
  have h1 : k = .P := h1
  subst h1
  cases s <;> simp [Gr] at h

/-- The next type on the side `s`. -/
def oth : Kd → Kd
  | .A1 => .A2 | .A2 => .A1 | .B1 => .B2 | .B2 => .B1 | .P => .P

/-- The value on the other side. -/
def ov (p : Ps) (x : ℝ) : Kd → ℝ
  | .A1 => p.v1 x | .A2 => p.v2 x | .B1 => p.v1 x | .B2 => p.v2 x | .P => x

theorem Gr.nx_s {k : Kd} {x : ℝ} (h : Gr s k) : p.nx ⟨k, x⟩ s = ⟨oth k, x⟩ := by
  unfold Ps.nx; rw [ite_eq_right h.nl]
  cases s <;> rcases h with rfl | rfl <;> rfl

theorem Gr.nx_o {k : Kd} {x : ℝ} (h : Gr s k) : p.nx ⟨k, x⟩ s.opp = ⟨.P, ov p x k⟩ := by
  unfold Ps.nx; rw [ite_eq_right h.nl]
  cases s <;> rcases h with rfl | rfl <;> rfl

theorem Gr.oth {k : Kd} (h : Gr s k) : Gr s (oth k) := by
  cases s <;> rcases h with rfl | rfl <;> simp [Gr, P464.oth]

/-- The geometry of a tree. -/
structure TGeo (p : Ps) (t : Ty) (s : Side) (ω : Om) : Prop where
  sg : ∀ ν, Gr s (tyT p t ν).k → SG ((Ts p t).S ν) (ω ν)
  full : ∀ ν, Gr s (tyT p t ν).k → Full ((Ts p t).S ν) s.opp (ω ν)
  reg : ∀ ν, Gr s (tyT p t ν).k → ((Ts p t).S ν).reg (ω ν) = H \ (ω ν).finiteTrace
  all : volume (H \ (Ts p t).rg (Typed.Nf p (tyT p t) 0) ω) = 0

theorem ae_tgeo (ht : p.Vt t) : ∀ᵐ ω ∂(Ts p t).P, TGeo p t s ω := by
  have h := Ts_ok ht
  have hpr := fun ν => (h ν).prob
  have key : ∀ ν, ∀ᵐ ω ∂(Ts p t).P, Gr s (tyT p t ν).k →
      SG ((Ts p t).S ν) (ω ν) ∧ Full ((Ts p t).S ν) s.opp (ω ν) ∧ ((Ts p t).S ν).reg (ω ν) = H \ (ω ν).finiteTrace := fun ν => by
    by_cases hk : Gr s (tyT p t ν).k
    · have hl : ¬ p.Leaf (tyT p t ν) := hk.nl
      have hf := Ps.fits (tyT_vt ht ν) hl
      have e : (Ts p t).S ν = std (p.yl (tyT p t ν)) (p.ht (tyT p t ν).x) (Pm.sg (tyT p t ν).k) := ite_eq_right hl
      have hw : 0 ≤ s.opp.select (wl (p.yl (tyT p t ν)) (p.ht (tyT p t ν).x) (Pm.sg (tyT p t ν).k))
          (wr (p.yl (tyT p t ν)) (p.ht (tyT p t ν).x) (Pm.sg (tyT p t ν).k)) := by
        have h2 := lm4_pos.ne'
        generalize tyT p t ν = τ at hk
        obtain ⟨k, x⟩ := τ
        refine le_of_eq ?_
        cases s <;> rcases hk with hk | hk <;> have hk : k = _ := hk <;> subst hk
        · show (0 : ℝ) = -1 + -1 * (p.ht x - lm4 - p.ht x) / lm4
          field_simp; ring
        · show (0 : ℝ) = -1 + 1 * (p.ht x + lm4 - p.ht x) / lm4
          field_simp; ring
        · show (0 : ℝ) = -1 - 1 * (p.ht x - lm4 - p.ht x) / lm4
          field_simp; ring
        · show (0 : ℝ) = -1 - -1 * (p.ht x + lm4 - p.ht x) / lm4
          field_simp; ring
      refine ((measurePreserving_eval_infinitePi (fun ν => ((Ts p t).S ν).law) ν).quasiMeasurePreserving.ae
        (p := fun c => SG ((Ts p t).S ν) c ∧ Full ((Ts p t).S ν) s.opp c ∧ ((Ts p t).S ν).reg c = H \ c.finiteTrace) ?_).mono fun _ h _ => h
      rw [e]
      filter_upwards [ae_SG hf, ae_Full hf s.opp hw, kd_reg hf.wl hf.wr] with c a b d using ⟨a, b, d⟩
    · exact ae_of_all _ fun _ h => absurd h hk
  filter_upwards [ae_all_iff.2 key, (Ts_typed ht).full h] with ω a b
  exact ⟨fun ν h => (a ν h).1, fun ν h => (a ν h).2.1, fun ν h => (a ν h).2.2, b⟩

section

/-- The nodes which are not final. -/
theorem ty_nl {i : Ix} {ν : Nd} (h : Gr s (tyT p t ν).k) (hi : i.1 = s) : Gr s (tyT p t (i :: ν)).k ∧ (tyT p t (i :: ν)).k = oth (tyT p t ν).k ∧
    (tyT p t (i :: ν)).x = (tyT p t ν).x := by
  have e : tyT p t (i :: ν) = ⟨oth (tyT p t ν).k, (tyT p t ν).x⟩ := by
    show p.nx (tyT p t ν) i.1 = _
    rw [hi]; exact h.nx_s
  rw [e]; exact ⟨h.oth, rfl, rfl⟩

theorem ty_lf {i : Ix} {ν : Nd} (h : Gr s (tyT p t ν).k) (hi : i.1 = s.opp) : tyT p t (i :: ν) = ⟨.P, ov p (tyT p t ν).x (tyT p t ν).k⟩ := by
  show p.nx (tyT p t ν) i.1 = _
  rw [hi]; exact h.nx_o

theorem side_or (a b : Side) : a = b ∨ a = b.opp := by cases a <;> cases b <;> simp [Side.opp]

theorem opp_opp (a : Side) : a.opp.opp = a := by cases a <;> rfl

theorem not_P {k : Kd} (h : Gr s k) : k ≠ .P := by cases s <;> rcases h with rfl | rfl <;> simp

end

/-! ### The trees with one height -/

variable {ω : Om}

theorem ov1 {k : Kd} (h : Gr s k) : p1.Leaf ⟨.P, ov p1 0 k⟩ := by
  refine ⟨rfl, ?_⟩
  cases s <;> rcases h with rfl | rfl
  · exact Or.inl (zero_sub _)
  · exact Or.inr (zero_add _)
  · exact Or.inl (zero_sub _)
  · exact Or.inr (zero_add _)

theorem ov_ne {k : Kd} (h : Gr s k) {v : ℝ} (hv : v = -lm4 ∨ v = lm4) : ov p1 0 k = v ∨ ov p1 0 (oth k) = v := by
  have e1 : p1.v1 0 = -lm4 := zero_sub _
  have e2 : p1.v2 0 = lm4 := zero_add _
  cases s <;> rcases h with rfl | rfl <;> simp only [ov, oth, e1, e2] <;> tauto

/-- A node with a line. -/
def Ln (s : Side) (t : Ty) (ν : Nd) : Prop := Gr s (tyT p1 t ν).k ∧ (tyT p1 t ν).x = 0

/-- The values which end the tree. -/
abbrev Nx (t : Ty) : Set Nd := Typed.Nf p1 (tyT p1 t) 0

theorem Ln.nf {ν : Nd} (h : Ln s t ν) : ν ∈ Nx t := fun h' => h.1.nl h'.2

theorem Ln.next {ν : Nd} (h : Ln s t ν) {i : Ix} (hi : i.1 = s) : Ln s t (i :: ν) ∧ (tyT p1 t (i :: ν)).k = oth (tyT p1 t ν).k := by
  obtain ⟨a, b, c⟩ := ty_nl h.1 hi
  exact ⟨⟨a, c.trans h.2⟩, b⟩

theorem Ln.last {ν : Nd} (h : Ln s t ν) {i : Ix} (hi : i.1 = s.opp) : tyT p1 t (i :: ν) = ⟨.P, ov p1 0 (tyT p1 t ν).k⟩ := by
  rw [ty_lf h.1 hi, h.2]

theorem Ln.last_nf {ν : Nd} (h : Ln s t ν) {i : Ix} (hi : i.1 = s.opp) : i :: ν ∉ Nx t := fun h' => h' ⟨Nat.zero_le _, by
  rw [h.last hi]; exact ov1 h.1⟩

variable (hr : Ln s t [])
include hr

/-- A node has a line, or it is a child on the other side of a line. -/
theorem ty_cases : ∀ {ν : Nd}, tl (Nx t) ν → Ln s t ν ∨ ∃ i κ, ν = i :: κ ∧ i.1 = s.opp ∧ Ln s t κ
  | [], _ => Or.inl hr
  | i :: ν, h => by
    rcases ty_cases (ν := ν) h.1 with h1 | ⟨j, κ, rfl, hj, h1⟩
    · rcases side_or i.1 s with hi | hi
      · exact Or.inl (h1.next hi).1
      · exact Or.inr ⟨i, ν, rfl, hi, h1⟩
    · exact absurd h.2 (h1.last_nf hj)

variable (hG : TGeo p1 t s ω) (hv : p1.Vt t)
include hG hv

/-- The line's side is a part of the side of the root. -/
theorem side_in : ∀ {ν : Nd}, tl (Nx t) ν → ω ∈ (Ts p1 t).ex ν → Ln s t ν → (Ts p1 t).ch ν ω '' shore s ⊆ shore s
  | [], _, _, _ => by show id '' _ ⊆ _; rw [image_id]
  | i :: ν, h, hx, hl => by
    have h1 : Ln s t ν := (ty_cases hr h.1).resolve_right (by
      rintro ⟨j, κ, rfl, hj, h1⟩; exact absurd h.2 (h1.last_nf hj))
    have hi : i.1 = s := (side_or i.1 s).resolve_right fun hi => by
      have := hl.1; rw [h1.last hi] at this; exact not_P this rfl
    have hS := hG.sg ν h1.1
    have hgd := ((Ts_ok hv) ν).gd i (ω ν)
    have h2 : ((Ts p1 t).S ν).kid i (ω ν) '' shore s ⊆ shore s := by
      have hsc : shore s ⊆ closure half := N5_3Fin.shore_subset
      refine ((hgd.cont.mono hsc).image_closure).trans (closure_mono ?_)
      rintro _ ⟨z, hz, rfl⟩
      have := hS.base i hx.2 z (by rw [hi]; exact hz)
      rwa [hi] at this
    show (Ts p1 t).ch ν ω ∘ ((Ts p1 t).S ν).kid i (ω ν) '' _ ⊆ _
    rw [image_comp]
    exact (image_mono h2).trans (side_in h.1 hx.1 h1)

omit hr in
/-- The child which contains the other side contains the endpoints. -/
theorem kid_zero {ν : Nd} (hl : Ln s t ν) {i : Ix} (hi : i.1 = s.opp) (hok : ω ν ∈ ((Ts p1 t).S ν).ok i) :
    shore s.opp ⊆ ((Ts p1 t).S ν).kid i (ω ν) '' closure half := by
  obtain ⟨j, hj, hj1, hj2⟩ := hG.full ν hl.1
  by_cases e : i = j
  · rw [e]; exact hj2
  · exfalso
    have hS := hG.sg ν hl.1
    have hd := hS.lg.same i j e hok hj (hi.trans hj1.symm)
    have h1 : realPt (s.opp.sign) ∈ s.opp.physicalRay := ⟨s.opp.sign, by
      show 0 < s.opp.sign * s.opp.sign
      rw [N4_5G.sign_sq]; exact one_pos, rfl⟩
    have h2 := hS.base i hok _ (by rw [hi]; exact h1)
    rw [hi] at h2
    exact disjoint_left.1 hd ⟨_, N5_3Fin.shore_subset (subset_closure h1), rfl⟩ (hj2 (subset_closure h2))

/-- **Each final cell touches the side.** -/
theorem near_side {ν : Nd} (h : (Ts p1 t).bd (Nx t) ω ν) : ((Ts p1 t).ch ν ω '' closure half ∩ shore s).Nonempty := by
  rcases ty_cases hr h.1.1 with h1 | ⟨i, κ, rfl, hi, h1⟩
  · exact absurd h1.nf h.1.2
  have h2 := kid_zero hG hv h1 hi h.2.2
  have hz : ∀ a : Side, IGBlueprint.pt 0 ∈ shore a := fun a => N14_1.zero_mem_closure_ray a
  obtain ⟨y, hy, e⟩ := h2 (hz _)
  refine ⟨(Ts p1 t).ch κ ω (IGBlueprint.pt 0), ⟨y, hy, ?_⟩, side_in hr hG hv h.1.1.1 h.2.1 h1 ⟨_, hz s, rfl⟩⟩
  show (Ts p1 t).ch κ ω (_ ) = _
  rw [e]

/-- The final cells with the value `v`. -/
def Gd' (t : Ty) (ω : Om) (v : ℝ) : Set ℂ := ⋃ ν, ⋃ _ : (Ts p1 t).bd (Nx t) ω ν ∧ (tyT p1 t ν).x = v, V ((Ts p1 t).ch ν ω)

omit hr hG in
theorem kid_cl {ν : Nd} {i : Ix} {v : ℝ} (hb : (Ts p1 t).bd (Nx t) ω (i :: ν)) (hx : (tyT p1 t (i :: ν)).x = v) {z : Sph}
    (hz : z ∈ ((Ts p1 t).S ν).kid i (ω ν) '' closure half) : (Ts p1 t).ch ν ω z ∈ closure (IGBlueprint.pt '' Gd' t ω v) := by
  obtain ⟨y, hy, rfl⟩ := hz
  have h1 : (Ts p1 t).ch (i :: ν) ω y ∈ closure (IGBlueprint.pt '' V ((Ts p1 t).ch (i :: ν) ω)) := by
    rw [closure_V ((Ts_ok hv).gd _ ω)]; exact ⟨y, hy, rfl⟩
  exact closure_mono (image_mono (show V _ ⊆ Gd' t ω v from fun w hw => mem_iUnion₂.2 ⟨i :: ν, ⟨hb, hx⟩, hw⟩)) h1

omit hr in
/-- **A line is covered by the final cells of either value.** -/
theorem line_cov {ν : Nd} (htl : tl (Nx t) ν) (hex : ω ∈ (Ts p1 t).ex ν) (h1 : Ln s t ν) {v : ℝ} (hvv : v = -lm4 ∨ v = lm4) {z : Sph}
    (hz : z ∈ (ω ν).trace) (hzh : z ∈ half) : (Ts p1 t).ch ν ω z ∈ closure (IGBlueprint.pt '' Gd' t ω v) := by
  have hS := hG.sg ν h1.1
  rcases ov_ne h1.1 hvv with e | e
  · obtain ⟨i, hi, hi1, hz1⟩ := hS.sides s.opp z hz hzh
    exact kid_cl hv ⟨⟨⟨htl, h1.nf⟩, h1.last_nf hi1⟩, ⟨hex, hi⟩⟩ (by rw [h1.last hi1]; exact e) hz1
  · obtain ⟨i, hi, hi1, hz1⟩ := hS.sides s z hz hzh
    obtain ⟨h2, h3⟩ := h1.next hi1
    have hz2 := hS.tr i hi z hz1 hz
    rw [hi1] at hz2
    obtain ⟨y, hy, rfl⟩ := hz2
    obtain ⟨j, hj, hj1, hj2⟩ := hG.full (i :: ν) h2.1
    refine kid_cl (ν := i :: ν) (i := j) hv ⟨⟨⟨⟨htl, h1.nf⟩, h2.nf⟩, h2.last_nf hj1⟩, ⟨⟨hex, hi⟩, hj⟩⟩ ?_ (hj2 hy)
    rw [h2.last hj1, h3]; exact e

/-- **A point outside the final cells is a limit of final cells of either value.** -/
theorem tree_cover {v : ℝ} (hvv : v = -lm4 ∨ v = lm4) {z : ℂ} (hz : z ∈ H) (hn : z ∉ (Ts p1 t).rg (Nx t) ω) : z ∈ closure (Gd' t ω v) := by
  have hO := Ts_ok hv
  by_contra hc
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (QuantumZipper.isOpen_H.inter isClosed_closure.isOpen_compl) z ⟨hz, hc⟩
  have hB : ball z ε ⊆ H := fun w hw => (hball hw).1
  have hB2 : ∀ w ∈ ball z ε, IGBlueprint.pt w ∉ closure (IGBlueprint.pt '' Gd' t ω v) := fun w hw h => by
    refine (hball hw).2 ?_
    rwa [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
  obtain ⟨w, hw, hwr⟩ : ∃ w ∈ ball z ε, w ∈ (Ts p1 t).rg (Nx t) ω := by
    by_contra! hno
    have h1 : volume (ball z ε) = 0 := measure_mono_null (show ball z ε ⊆ H \ _ from fun w hw => ⟨hB hw, hno w hw⟩) hG.all
    exact (isOpen_ball.measure_pos volume ⟨z, mem_ball_self hε⟩).ne' h1
  obtain ⟨μ, hμ, hwμ⟩ := mem_iUnion₂.1 hwr
  have key : ∀ ν : Nd, tl (Nx t) ν → ω ∈ (Ts p1 t).ex ν → w ∈ V ((Ts p1 t).ch ν ω) → ball z ε ⊆ V ((Ts p1 t).ch ν ω) := by
    intro ν
    induction ν with
    | nil => intro _ _ _; rw [show V ((Ts p1 t).ch [] ω) = H from V_id]; exact hB
    | cons i ν ih =>
      intro h1 h2 h3
      have h4 := ih h1.1 h2.1 (hO.V_mono _ _ _ h3)
      have hl : Ln s t ν := (ty_cases hr h1.1).resolve_right (by
        rintro ⟨j, κ, rfl, hj, h5⟩; exact absurd h1.2 (h5.last_nf hj))
      have hsub : ball z ε ⊆ localCoord ((Ts p1 t).ch ν ω) '' ((Ts p1 t).S ν).reg (ω ν) := fun a ha => by
        obtain ⟨y, hy, rfl⟩ := h4 ha
        refine ⟨y, ?_, rfl⟩
        rw [hG.reg ν hl.1]
        refine ⟨hy, fun hy' => hB2 _ ha ?_⟩
        rw [((hO.gd ν ω).coe hy).2.symm]
        exact line_cov hG hv h1.1 h2.1 hl hvv hy' ⟨y, hy, rfl⟩
      set R' := ⋃ j, ⋃ _ : j ≠ i ∧ ω ν ∈ ((Ts p1 t).S ν).ok j, V ((Ts p1 t).ch (j :: ν) ω) with hR'
      have hR'o : IsOpen R' := isOpen_iUnion fun j => isOpen_iUnion fun _ => (hO.gd _ ω).V_open
      refine (isPreconnected_ball).subset_left_of_subset_union (hO.gd (i :: ν) ω).V_open hR'o ?_ ?_ ⟨w, hw, h3⟩
      · refine disjoint_left.2 fun y hy hy' => ?_
        obtain ⟨j, ⟨hne, hj⟩, hyj⟩ := mem_iUnion₂.1 hy'
        exact hne (List.cons.inj (hO.same_gen (ν := i :: ν) (ν' := j :: ν) rfl h2 ⟨h2.1, hj⟩ hy hyj)).1.symm
      · intro a ha
        obtain ⟨y, hy, rfl⟩ := hsub ha
        obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 hy
        have h5 : localCoord ((Ts p1 t).ch ν ω) y ∈ V ((Ts p1 t).ch (j :: ν) ω) := by rw [hO.V_cons]; exact ⟨y, hyj, rfl⟩
        by_cases e : j = i
        · left; rwa [← e]
        · right; exact mem_iUnion₂.2 ⟨j, ⟨e, hj⟩, h5⟩
  exact hn (mem_iUnion₂.2 ⟨μ, hμ, key μ hμ.1.1 hμ.2 hwμ (mem_ball_self hε)⟩)

end CriticalFK.P464
