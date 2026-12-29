import CriticalFK.P25NbA

/-! P25, labels of neighbours: two cells of the tree with a common arc in their boundaries. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P25

/-- Two lists: one is a tail of the other, or they branch. -/
theorem list_branch {α : Type} (a b : List α) : a <:+ b ∨ b <:+ a ∨
    ∃ (l l' μ : List α) (i j : α), i ≠ j ∧ a = l ++ i :: μ ∧ b = l' ++ j :: μ := by
  induction a using List.reverseRecOn generalizing b with
  | nil => exact Or.inl (List.nil_suffix)
  | append_singleton a x ih =>
    rcases List.eq_nil_or_concat b with rfl | ⟨b, y, e⟩
    · exact Or.inr (Or.inl List.nil_suffix)
    rw [List.concat_eq_append] at e
    subst e
    by_cases hxy : x = y
    · subst hxy
      rcases ih b with ⟨l, h⟩ | ⟨l, h⟩ | ⟨l, l', μ, i, j, hij, h1, h2⟩
      · exact Or.inl ⟨l, by rw [← h, List.append_assoc]⟩
      · exact Or.inr (Or.inl ⟨l, by rw [← h, List.append_assoc]⟩)
      · exact Or.inr (Or.inr ⟨l, l', μ ++ [x], i, j, hij, by rw [h1]; simp, by rw [h2]; simp⟩)
    · exact Or.inr (Or.inr ⟨a, b, [], x, y, hxy, rfl, rfl⟩)

namespace Tr
variable {T : Tr} {B : ℝ}

theorem tl_append {A : Set Nd} {κ : Nd} : ∀ {l : Nd}, tl A (l ++ κ) → tl A κ
  | [], h => h
  | _ :: _, h => tl_append h.1

theorem tl_mem {A : Set Nd} {κ : Nd} : ∀ {l : Nd}, l ≠ [] → tl A (l ++ κ) → κ ∈ A
  | [], h, _ => absurd rfl h
  | [_], _, h => h.2
  | _ :: j :: l, _, h => tl_mem (l := j :: l) (by simp) h.1

theorem ex_append {ω : Om} {κ : Nd} : ∀ {l : Nd}, ω ∈ T.ex (l ++ κ) → ω ∈ T.ex κ
  | [], h => h
  | _ :: _, h => ex_append h.1

/-- The cell on the sphere. -/
def cs (T : Tr) (κ : Nd) (ω : Om) : Set Sph := T.ch κ ω '' half

theorem Ok.cs_eq (h : T.Ok B) (κ : Nd) (ω : Om) : T.cs κ ω = IGBlueprint.pt '' V (T.ch κ ω) :=
  (h.gd κ ω).pt_V

theorem Ok.cs_open (h : T.Ok B) (κ : Nd) (ω : Om) : IsOpen (T.cs κ ω) := by
  rw [h.cs_eq]; exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (h.gd κ ω).V_open

theorem Ok.cs_append (h : T.Ok B) {κ : Nd} {ω : Om} : ∀ l : Nd, T.cs (l ++ κ) ω ⊆ T.cs κ ω
  | [] => subset_rfl
  | i :: l => by
    refine subset_trans ?_ (h.cs_append l)
    rw [h.cs_eq, h.cs_eq]; exact image_mono (h.V_mono i (l ++ κ) ω)

theorem Ok.cs_disj (h : T.Ok B) {ω : Om} {μ : Nd} {i j : Ix} (hij : i ≠ j) (h1 : ω ∈ T.ex (i :: μ))
    (h2 : ω ∈ T.ex (j :: μ)) : Disjoint (T.cs (i :: μ) ω) (T.cs (j :: μ) ω) := by
  rw [h.cs_eq, h.cs_eq]
  refine disjoint_left.2 ?_
  rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', e⟩
  obtain rfl : z' = z := OnePoint.coe_injective e
  exact hij (List.cons.inj (h.same_gen (show (i :: μ).length = (j :: μ).length from rfl) h1 h2 hz hz')).1

end Tr

/-- The cells of a chord on the sphere. -/
theorem kd_half {l r : ℝ} {i : Ix} {c : Curve} (hc : c ∈ oks l r i) :
    kd l r i c '' half = onSphere (pk l r i.1 i.2 c).dom := by
  rw [(kd_gd i c).pt_V, V_kd hc]; rfl

/-- There is an interval of the ray `s` of the node which is mapped into `L`. -/
def Sn (T : Tr) (ω : Om) (L : Set Sph) (κ : Nd) (s : Side) : Prop :=
  ∃ u v, u < v ∧ Icc u v ⊆ s.ray ∧ ∀ x ∈ Icc u v, T.ch κ ω (realPt x) ∈ L

section
variable {T : Tr} {B : ℝ} (h : T.Ok B) {ω : Om} {L : Set Sph} {κ : Nd} {s₀ σ : ℝ} {x : ℝ × ℝ}
  (hS : T.S κ = std x s₀ σ)
include h hS

theorem cs_std {j : Ix} (hj : ω κ ∈ (T.S κ).ok j) : (ω κ ∈ oks (wl x s₀ σ) (wr x s₀ σ) j) ∧
    T.ch (j :: κ) ω = T.ch κ ω ∘ (pk (wl x s₀ σ) (wr x s₀ σ) j.1 j.2 (ω κ)).chart ∧
    T.cs (j :: κ) ω = T.ch κ ω '' onSphere (pk (wl x s₀ σ) (wr x s₀ σ) j.1 j.2 (ω κ)).dom ∧
    closure (T.cs (j :: κ) ω) =
      T.ch κ ω '' closure (onSphere (pk (wl x s₀ σ) (wr x s₀ σ) j.1 j.2 (ω κ)).dom) := by
  rw [hS] at hj
  have hj' : ω κ ∈ oks (wl x s₀ σ) (wr x s₀ σ) j := hj
  have e1 : T.ch (j :: κ) ω = T.ch κ ω ∘ (pk (wl x s₀ σ) (wr x s₀ σ) j.1 j.2 (ω κ)).chart := by
    show T.ch κ ω ∘ (T.S κ).kid j (ω κ) = _
    rw [hS, ← kd_eq hj']; rfl
  have e2 : T.cs (j :: κ) ω =
      T.ch κ ω '' onSphere (pk (wl x s₀ σ) (wr x s₀ σ) j.1 j.2 (ω κ)).dom := by
    unfold Tr.cs
    rw [e1, image_comp, ← kd_half hj', kd_eq hj']
  refine ⟨hj', e1, e2, ?_⟩
  rw [e2]
  refine (h.gd κ ω).closure_image fun z hz => subset_closure ?_
  exact (N6_6Region.dom_in hj'.1.1 hz).1

/-- **Descent.** The arc stays on the same ray of the next cell. -/
theorem Sn.step (hx : T.vl κ = x) (h0 : volume (ω κ).realTrace = 0) {j : Ix} (hj : ω κ ∈ (T.S κ).ok j)
    (hL : L ⊆ closure (T.cs (j :: κ) ω)) {s : Side} (hs : Sn T ω L κ s) :
    Sn T ω L (j :: κ) s ∧ s.select (T.vl (j :: κ)).1 (T.vl (j :: κ)).2 =
      s.select (T.vl κ).1 (T.vl κ).2 := by
  obtain ⟨hj', e1, -, e3⟩ := cs_std h hS hj
  set q := pk (wl x s₀ σ) (wr x s₀ σ) j.1 j.2 (ω κ) with hq
  have hqc : q.ofChord (ω κ) := hj'.1.1
  have hqs : q.side = j.1 := hj'.1.2.1
  obtain ⟨u, v, huv, h1, h2⟩ := hs
  have hcl : ∀ y ∈ Icc u v, realPt y ∈ closure (onSphere q.dom) := fun y hy => by
    have h3 := hL (h2 y hy)
    rw [e3] at h3
    obtain ⟨z, hz, e⟩ := h3
    have hz' : z ∈ closure half := closure_mono (fun w hw => (N6_6Region.dom_in hqc hw).1) hz
    rw [← (h.gd κ ω).inj hz' (N4_5B.realPt_mem_frontier y).1 e]; exact hz
  obtain ⟨y, hy, hyn⟩ : ∃ y ∈ Ioo u v, y ∉ (ω κ).realTrace := by
    by_contra! hc
    have : volume (Ioo u v) ≤ 0 := h0 ▸ measure_mono (fun y hy => hc y hy)
    rw [Real.volume_Ioo, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
    linarith
  have hyI : y ∈ Icc u v := Ioo_subset_Icc_self hy
  have hyb : realPt y ∈ q.base := by
    rcases N6_6Region.closed_cases hqc (hcl y hyI) with k | k | ⟨t, -, k⟩
    · exact ((N4_5B.realPt_mem_frontier y).2 (N6_6Region.dom_in hqc k).1).elim
    · exact k
    · exact (hyn (show realPt y ∈ (ω κ).trace from k ▸ N9_8.run_mem_trace _ t)).elim
  have hside : j.1 = s := by
    obtain ⟨y', hy', e⟩ := hqc.2.2.2.2.2.1 hyb
    have : y' = y := Complex.ofReal_injective (OnePoint.coe_injective e)
    subst this
    rw [← hqs]; exact N14_1.side_eq_of_ray hy' (h1 hyI)
  refine ⟨?_, ?_⟩
  · -- a small interval in the base
    obtain ⟨O, hO, hOb⟩ : ∃ O : Set ℝ, IsOpen O ∧ q.base = realPt '' O := by
      have hcn : ∀ a : ℝ, Continuous fun z : ℝ => a * z := fun a => continuous_const.mul continuous_id
      obtain ⟨a, -, -, ⟨-, -, e⟩ | ⟨-, b, -, -, e⟩⟩ := MoT.S12G.base_eq ⟨hj'.2.1, good_chord hj'.2⟩ hqc
      · exact ⟨_, isOpen_lt continuous_const (hcn _), e⟩
      · exact ⟨_, (isOpen_lt continuous_const (hcn _)).inter (isOpen_lt (hcn _) continuous_const), e⟩
    have hyO : y ∈ O := by
      rw [hOb] at hyb
      obtain ⟨y', hy', e⟩ := hyb
      have : y' = y := Complex.ofReal_injective (OnePoint.coe_injective e)
      exact this ▸ hy'
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (hO.inter isOpen_Ioo) y ⟨hyO, hy⟩
    have hI : Icc y (y + ε / 2) ⊆ O ∩ Ioo u v := fun z hz => hb (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hz.1, hz.2])
    have hrp : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
    obtain ⟨u', v', huv', h3, h4⟩ := arc_pull (gd_chart hqc).1 (s := q.side) (γ := realPt)
      (show y < y + ε / 2 by linarith) hrp.continuousOn
      (fun a _ b _ e => Complex.ofReal_injective (OnePoint.coe_injective e)) (by
        show _ ⊆ q.base
        rw [hOb]; exact image_mono fun z hz => (hI hz).1)
    refine ⟨u', v', huv', by rw [← hside, ← hqs]; exact h3, fun z hz => ?_⟩
    obtain ⟨w, hw, e⟩ := h4 z hz
    rw [e1]
    show T.ch κ ω (q.chart (realPt z)) ∈ L
    rw [← e]; exact h2 w (Ioo_subset_Icc_self (hI hw).2)
  · have e : T.vl (j :: κ) = if j.1 = .left then (x.1, s₀ - σ * lm4) else (s₀ + σ * lm4, x.2) := by
      show (T.S κ).lr j = _
      rw [hS]; rfl
    rw [e, hx, ← hside]
    rcases j.1 with _ | _ <;> rfl

end

/-- The nodes which are split are split by a line. -/
theorem T0_std {p : Pm} {κ : Nd} (hκ : κ ∈ Typed.Nf p (ty0 p)) : ¬ p.Leaf (ty0 p κ) ∧
    (T0 p).S κ = std ((T0 p).vl κ) (p.ht (ty0 p κ).x) (Pm.sg (ty0 p κ).k) := by
  have h1 : ¬ p.Leaf (ty0 p κ) := by
    intro hl
    refine hκ ⟨?_, hl⟩
    rintro rfl
    rcases hl.2 with e | e
    · have := p.ha; have e' : (0 : ℝ) = -p.a := e; linarith
    · have := p.hb; have e' : (0 : ℝ) = p.b := e; linarith
  refine ⟨h1, ?_⟩
  rw [T0_vl]
  exact ite_eq_right h1

/-- The good samples: the lines do not cover an interval of the boundary. -/
def Nice (p : Pm) (ω : Om) : Prop := ∀ κ ∈ Typed.Nf p (ty0 p), volume (ω κ).realTrace = 0

theorem ae_nice (p : Pm) : ∀ᵐ ω ∂(T0 p).P, Nice p ω := by
  have hpr := fun ν => (T0_ok p ν).prob
  refine ae_all_iff.2 fun κ => ?_
  by_cases hκ : κ ∈ Typed.Nf p (ty0 p)
  · obtain ⟨hl, hS⟩ := T0_std hκ
    have hf := Pm.fits (ty0_vt p κ) hl
    have h1 : ∀ᵐ c ∂((T0 p).S κ).law, volume c.realTrace = 0 := by
      rw [hS, T0_vl]; exact ln_null hf.wl hf.wr
    filter_upwards [(measurePreserving_eval_infinitePi (fun ν => ((T0 p).S ν).law)
      κ).quasiMeasurePreserving.ae h1] with ω h2 _ using h2
  · exact ae_of_all _ fun ω h => absurd h hκ

/-- Descent down to a node of the boundary. -/
theorem Sn.down {p : Pm} {ω : Om} (hn : Nice p ω) {L : Set Sph} {s : Side} {κ : Nd} : ∀ l : Nd,
    Tr.tl (Typed.Nf p (ty0 p)) (l ++ κ) → ω ∈ (T0 p).ex (l ++ κ) → L ⊆ closure ((T0 p).cs (l ++ κ) ω) →
    Sn (T0 p) ω L κ s → Sn (T0 p) ω L (l ++ κ) s ∧
      s.select ((T0 p).vl (l ++ κ)).1 ((T0 p).vl (l ++ κ)).2 = s.select ((T0 p).vl κ).1 ((T0 p).vl κ).2
  | [], _, _, _, h => ⟨h, rfl⟩
  | j :: l, h1, h2, h3, h => by
    have hm : (T0 p).cs (j :: (l ++ κ)) ω ⊆ (T0 p).cs (l ++ κ) ω := (T0_ok p).cs_append [j]
    obtain ⟨h4, h5⟩ := Sn.down hn l h1.1 h2.1 (h3.trans (closure_mono hm)) h
    obtain ⟨h6, h7⟩ := h4.step (T0_ok p) (T0_std h1.2).2 rfl (hn _ h1.2) h2.2 h3
    exact ⟨h6, h7.trans h5⟩

theorem opp_select {s : Side} : s.opp ≠ s := by cases s <;> exact fun h => nomatch h

/-- **Two final cells with a common arc in their boundaries have different values.** -/
theorem T0_sep {p : Pm} {ω : Om} (hn : Nice p ω) {ν ν' : Nd}
    (h1 : (T0 p).bd (Typed.Nf p (ty0 p)) ω ν) (h2 : (T0 p).bd (Typed.Nf p (ty0 p)) ω ν') (hne : ν ≠ ν')
    {L : Set Sph} (hL : IsConnected L) (hnt : L.Nontrivial) (h3 : L ⊆ closure ((T0 p).cs ν ω))
    (h4 : L ⊆ closure ((T0 p).cs ν' ω)) : ((T0 p).vl ν).1 ≠ ((T0 p).vl ν').1 := by
  have hT := T0_ok p
  have hvl : ∀ {κ}, (T0 p).bd (Typed.Nf p (ty0 p)) ω κ → ((T0 p).vl κ).1 = ((T0 p).vl κ).2 := by
    intro κ hκ
    obtain ⟨-, hl⟩ : κ ≠ [] ∧ p.Leaf (ty0 p κ) := not_not.1 hκ.1.2
    rw [T0_vl]
    have key : ∀ t : Ty, t.k = .P → p.yl t = (t.x, t.x) := fun ⟨k, x⟩ h => by
      obtain rfl : k = .P := h
      rfl
    rw [key _ hl.1]
  rcases list_branch ν ν' with ⟨l, e⟩ | ⟨l, e⟩ | ⟨l, l', μ, i, j, hij, rfl, rfl⟩
  · have hl : l ≠ [] := by rintro rfl; exact hne e
    subst e; exact absurd (Tr.tl_mem hl h2.1.1) h1.1.2
  · have hl : l ≠ [] := by rintro rfl; exact hne e.symm
    subst e; exact absurd (Tr.tl_mem hl h1.1.1) h2.1.2
  have t1 := Tr.tl_append h1.1.1
  have x1 := Tr.ex_append h1.2
  have x2 := Tr.ex_append h2.2
  obtain ⟨hl, hS⟩ := T0_std t1.2
  have c1 : L ⊆ closure ((T0 p).cs (i :: μ) ω) := h3.trans (closure_mono (hT.cs_append l))
  have c2 : L ⊆ closure ((T0 p).cs (j :: μ) ω) := h4.trans (closure_mono (hT.cs_append l'))
  have d := hT.cs_disj hij x1 x2
  have d1 : Disjoint L ((T0 p).cs (i :: μ) ω) :=
    ((d.closure_right (hT.cs_open _ ω)).mono_right c2).symm
  have d2 : Disjoint L ((T0 p).cs (j :: μ) ω) :=
    ((d.symm.closure_right (hT.cs_open _ ω)).mono_right c1).symm
  obtain ⟨o1, a1, b1, g1⟩ := cs_std hT hS x1.2
  obtain ⟨o2, a2, b2, g2⟩ := cs_std hT hS x2.2
  set x := (T0 p).vl μ with hx
  set s₀ := p.ht (ty0 p μ).x
  set σ := Pm.sg (ty0 p μ).k with hσ
  set q := pk (wl x s₀ σ) (wr x s₀ σ) i.1 i.2 (ω μ) with hq
  set q' := pk (wl x s₀ σ) (wr x s₀ σ) j.1 j.2 (ω μ) with hq'
  have hd : q.dom ≠ q'.dom := by
    intro e
    rw [b1, b2, e] at d
    obtain ⟨z, hz⟩ : ((T0 p).cs (j :: μ) ω).Nonempty :=
      ⟨_, _, ⟨Complex.I, by show (0 : ℝ) < Complex.I.im; simp, rfl⟩, rfl⟩
    rw [b2] at hz
    exact disjoint_left.1 d hz hz
  obtain ⟨hs, hst⟩ := two_pockets (hT.gd μ ω) o1.2 o1.1.1 o2.1.1 hd hL hnt (g1 ▸ c1) (g2 ▸ c2)
    (b1 ▸ d1) (b2 ▸ d2)
  have S1 : Sn (T0 p) ω L (i :: μ) q.side.opp := by
    obtain ⟨u, v, k1, k2, k3⟩ := hst q (Or.inl rfl)
    exact ⟨u, v, k1, k2, fun y hy => by rw [a1]; exact k3 y hy⟩
  have S2 : Sn (T0 p) ω L (j :: μ) q'.side.opp := by
    obtain ⟨u, v, k1, k2, k3⟩ := hst q' (Or.inr rfl)
    exact ⟨u, v, k1, k2, fun y hy => by rw [a2]; exact k3 y hy⟩
  have r1 := (S1.down hn l h1.1.1 h1.2 h3).2
  have r2 := (S2.down hn l' h2.1.1 h2.2 h4).2
  have q1 : q.side = i.1 := o1.1.2.1
  have q2 : q'.side = j.1 := o2.1.2.1
  rw [q1] at r1 hs; rw [q2] at r2 hs
  have v1 : (T0 p).vl (i :: μ) = if i.1 = .left then (x.1, s₀ - σ * lm4) else (s₀ + σ * lm4, x.2) := by
    show ((T0 p).S μ).lr i = _
    rw [hS]; rfl
  have v2 : (T0 p).vl (j :: μ) = if j.1 = .left then (x.1, s₀ - σ * lm4) else (s₀ + σ * lm4, x.2) := by
    show ((T0 p).S μ).lr j = _
    rw [hS]; rfl
  have sel : ∀ {κ}, (T0 p).bd (Typed.Nf p (ty0 p)) ω κ → ∀ s : Side,
      s.select ((T0 p).vl κ).1 ((T0 p).vl κ).2 = ((T0 p).vl κ).1 := fun hκ s => by
    rw [← hvl hκ]; cases s <;> rfl
  rw [sel h1, v1] at r1
  rw [sel h2, v2] at r2
  rw [r1, r2]
  have hlm := lm4_pos
  have hsg : σ = 1 ∨ σ = -1 := (Pm.fits (ty0_vt p μ) hl).sg
  rcases hi : i.1 with _ | _ <;> rcases hj : j.1 with _ | _
  · exact absurd (hi.trans hj.symm) hs
  · show s₀ - σ * lm4 ≠ s₀ + σ * lm4
    rcases hsg with e | e <;> rw [e] <;> intro h <;> linarith
  · show s₀ + σ * lm4 ≠ s₀ - σ * lm4
    rcases hsg with e | e <;> rw [e] <;> intro h <;> linarith
  · exact absurd (hi.trans hj.symm) hs

end CriticalFK.P25
