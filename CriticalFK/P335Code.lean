import CriticalFK.P335CodeCoords
import CriticalFK.P30RingRec

/-! P335: the normalized chart code of a Jordan ring: existence and uniqueness. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P335
open CriticalFK.S15 CriticalFK.P30

abbrev RCode := C(ClosedRing, ℂ)

def ringMid : ClosedRing := ⟨(3 / 2 : ℝ), by
  rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]; norm_num⟩

theorem norm_ringMid : ‖ringMid.val‖ = 3 / 2 := by
  change ‖((3 / 2 : ℝ) : ℂ)‖ = _
  rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]

def cylOpen : Set Cyl := {x | 0 < (x.1 : ℝ) ∧ (x.1 : ℝ) < 1}

/-- `κ` is the chart of modulus `L` of the ring `a`, normalized on the positive ray. All quantifiers
run over compact or sigma-compact sets, so that the relation is Borel. -/
structure Good (L : ℝ) (κ : ClosedCode) (a : RCode) : Prop where
  pos : 0 < L
  diff : DifferentiableOn ℂ (cfun κ L) (ann (Real.exp (-L)))
  inj : ¬ ∃ q ∈ {q : Cyl × Cyl | (q.1 ∈ cylOpen ∧ q.2 ∈ cylOpen) ∧ q.1 ≠ q.2}, κ q.1 = κ q.2
  into : ∀ x, ∃ y ∈ (univ : Set ClosedRing), κ x = a y
  onto : ∀ y : ClosedRing, 1 < ‖y.val‖ ∧ ‖y.val‖ < 2 → ∃ x ∈ (univ : Set Cyl), a y = κ x
  inner : ∀ x : Cyl, (x.1 : ℝ) = 1 → ∃ y ∈ {y : ClosedRing | ‖y.val‖ = 1}, κ x = a y
  outer : ∀ x : Cyl, (x.1 : ℝ) = 0 → ∃ y ∈ {y : ClosedRing | ‖y.val‖ = 2}, κ x = a y
  miss : ¬ ∃ q ∈ {q : Cyl × ClosedRing | q.1 ∈ cylOpen ∧ (‖q.2.val‖ = 1 ∨ ‖q.2.val‖ = 2)},
    κ q.1 = a q.2
  norm : ∃ t ∈ (univ : Set Time), κ (t, 1) = a ringMid

theorem norm_eq_cplace {L : ℝ} (hL : 0 < L) {z : ℂ} (hz : z ∈ cann (Real.exp (-L))) :
    ‖z‖ = Real.exp (-L * (cplace L z).1) := by
  rw [← norm_cunplace, cunplace_cplace hL hz]

theorem ann_sub_cann (L : ℝ) : ann (Real.exp (-L)) ⊆ cann (Real.exp (-L)) :=
  fun _ hz => ⟨hz.1.le, hz.2.le⟩

theorem cplace_open {L : ℝ} (hL : 0 < L) {z : ℂ} (hz : z ∈ ann (Real.exp (-L))) :
    cplace L z ∈ cylOpen := by
  have h := norm_eq_cplace hL (ann_sub_cann L hz)
  have h1 := hz.1
  have h2 := hz.2
  rw [h] at h1 h2
  have h1 := Real.exp_lt_exp.1 h1
  have h2 := Real.exp_lt_one_iff.1 h2
  constructor <;> nlinarith

theorem cunplace_open {L : ℝ} (hL : 0 < L) {x : Cyl} (hx : x ∈ cylOpen) :
    cunplace L x ∈ ann (Real.exp (-L)) := by
  constructor <;> rw [norm_cunplace]
  · exact Real.exp_lt_exp.2 (by nlinarith [hx.2])
  · exact Real.exp_lt_one_iff.2 (by nlinarith [hx.1])

theorem cfun_cunplace {L : ℝ} (hL : 0 < L) (κ : ClosedCode) (x : Cyl) :
    cfun κ L (cunplace L x) = κ x := by
  rw [cfun, cplace_cunplace hL]

theorem Good.ringPar {L : ℝ} {κ : ClosedCode} {a : JordanRing ℂ} (G : Good L κ a.map)
    (ha : a.Jordan) : RingPar L (cfun κ L) a.domain (a.boundary false) (a.boundary true) := by
  have hL := G.pos
  refine ⟨hL, κ.continuous.comp_continuousOn (continuousOn_cplace hL), G.diff,
    ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨y, -, e⟩ := G.into (cplace L z)
    have hm : ¬ (‖y.val‖ = 1 ∨ ‖y.val‖ = 2) := fun h =>
      G.miss ⟨(cplace L z, y), ⟨cplace_open hL hz, h⟩, e⟩
    exact ⟨y, ⟨lt_of_le_of_ne y.2.1 fun h => hm (Or.inl h.symm),
      lt_of_le_of_ne y.2.2 fun h => hm (Or.inr h)⟩, e.symm⟩
  · intro z hz w hw e
    by_contra hn
    refine G.inj ⟨(cplace L z, cplace L w), ⟨⟨cplace_open hL hz, cplace_open hL hw⟩, fun h => hn ?_⟩, e⟩
    rw [← cunplace_cplace hL (ann_sub_cann L hz), ← cunplace_cplace hL (ann_sub_cann L hw)]
    exact congrArg _ h
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, -, e⟩ := G.onto y hy
    have h0 : (x.1 : ℝ) ≠ 0 := fun h => by
      obtain ⟨y', hy', e'⟩ := G.outer x h
      have : y = y' := ha (e.trans e')
      rw [this] at hy
      exact hy.2.ne hy'
    have h1 : (x.1 : ℝ) ≠ 1 := fun h => by
      obtain ⟨y', hy', e'⟩ := G.inner x h
      have : y = y' := ha (e.trans e')
      rw [this] at hy
      exact hy.1.ne' hy'
    exact ⟨cunplace L x, cunplace_open hL ⟨lt_of_le_of_ne x.1.2.1 h0.symm,
      lt_of_le_of_ne x.1.2.2 h1⟩, (cfun_cunplace hL κ x).trans e.symm⟩
  · intro z hz
    have hc : z ∈ cann (Real.exp (-L)) :=
      ⟨hz.ge, hz.le.trans (Real.exp_le_one_iff.2 (by linarith))⟩
    have h := norm_eq_cplace hL hc
    rw [hz] at h
    have h := Real.exp_injective h
    obtain ⟨y, hy, e⟩ := G.inner (cplace L z) (by nlinarith)
    exact ⟨y, by simpa using hy, e.symm⟩
  · intro z hz
    have hc : z ∈ cann (Real.exp (-L)) :=
      ⟨hz ▸ (Real.exp_le_one_iff.2 (by linarith)), hz.le⟩
    have h := norm_eq_cplace hL hc
    rw [hz, eq_comm, Real.exp_eq_one_iff] at h
    obtain ⟨y, hy, e⟩ := G.outer (cplace L z) (by
      rcases mul_eq_zero.1 h with h | h
      · linarith
      · exact h)
    exact ⟨y, by simpa using hy, e.symm⟩
  · refine (disjoint_image_iff ha).2 (disjoint_left.2 fun y hy h => ?_)
    have h : ‖y.val‖ = 1 := by simpa using h
    exact hy.1.ne' h
  · refine (disjoint_image_iff ha).2 (disjoint_left.2 fun y hy h => ?_)
    have h : ‖y.val‖ = 2 := by simpa using h
    exact hy.2.ne h
  · refine (disjoint_image_iff ha).2 (disjoint_left.2 fun y hy h => ?_)
    have hy : ‖y.val‖ = 1 := by simpa using hy
    have h : ‖y.val‖ = 2 := by simpa using h
    linarith

theorem exists_good {a : JordanRing ℂ} (ha : a.Jordan) : ∃ L κ, Good L κ a.map := by
  obtain ⟨g, H, e0, e1, e2⟩ := exists_topRing ha
  obtain ⟨L, h, P⟩ := H.uniform
  rw [← e0, ← e1, ← e2] at P
  have hL := P.pos
  obtain ⟨w, hw, hwm⟩ := P.bij.surjOn (show a.map ringMid ∈ a.domain from
    ⟨ringMid, by constructor <;> rw [norm_ringMid] <;> norm_num, rfl⟩)
  have hw0 : 0 < ‖w‖ := (Real.exp_pos _).trans hw.1
  let c : ℂ := w / (‖w‖ : ℂ)
  have hc : ‖c‖ = 1 := by
    rw [norm_div, Complex.norm_real, norm_norm, div_self hw0.ne']
  have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (by rw [hc]; exact one_ne_zero)
  have hcc : ∀ z ∈ cann (Real.exp (-L)), c * z ∈ cann (Real.exp (-L)) := fun z hz => by
    constructor <;> rw [norm_mul, hc, one_mul]
    exacts [hz.1, hz.2]
  have hco : ∀ z ∈ ann (Real.exp (-L)), c * z ∈ ann (Real.exp (-L)) := fun z hz => by
    constructor <;> rw [norm_mul, hc, one_mul]
    exacts [hz.1, hz.2]
  let κ : ClosedCode := ⟨fun x => h (c * cunplace L x),
    P.cont.comp_continuous (continuous_const.mul (continuous_cunplace L))
      (fun x => hcc _ (cunplace_mem hL x))⟩
  have hκ : ∀ x, κ x = h (c * cunplace L x) := fun _ => rfl
  have hin : ∀ x : Cyl, (x.1 : ℝ) = 1 → κ x ∈ a.boundary false := fun x hx =>
    P.inner _ (by rw [norm_mul, hc, one_mul, norm_cunplace, hx, mul_one])
  have hout : ∀ x : Cyl, (x.1 : ℝ) = 0 → κ x ∈ a.boundary true := fun x hx =>
    P.outer _ (by rw [norm_mul, hc, one_mul, norm_cunplace, hx, mul_zero, Real.exp_zero])
  have hop : ∀ x ∈ cylOpen, κ x ∈ a.domain := fun x hx =>
    P.bij.mapsTo (hco _ (cunplace_open hL hx))
  refine ⟨L, κ, hL, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (P.diff.comp ((differentiable_id.const_mul c).differentiableOn) hco).congr ?_
    intro z hz
    change h (c * cunplace L (cplace L z)) = h (c * z)
    rw [cunplace_cplace hL (ann_sub_cann L hz)]
  · rintro ⟨⟨x, y⟩, ⟨⟨hx, hy⟩, hn⟩, e⟩
    have h1 := P.bij.injOn (hco _ (cunplace_open hL hx)) (hco _ (cunplace_open hL hy)) e
    have h2 := congrArg (cplace L) (mul_left_cancel₀ hc0 h1)
    rw [cplace_cunplace hL, cplace_cunplace hL] at h2
    exact hn h2
  · intro x
    have : κ x ∈ range a.map := by
      by_cases h0 : (x.1 : ℝ) = 0
      · exact image_subset_range _ _ (hout x h0)
      by_cases h1 : (x.1 : ℝ) = 1
      · exact image_subset_range _ _ (hin x h1)
      exact image_subset_range _ _ (hop x ⟨lt_of_le_of_ne x.1.2.1 (Ne.symm h0),
        lt_of_le_of_ne x.1.2.2 h1⟩)
    obtain ⟨y, hy⟩ := this
    exact ⟨y, mem_univ _, hy.symm⟩
  · intro y hy
    obtain ⟨z, hz, e⟩ := P.bij.surjOn (show a.map y ∈ a.domain from ⟨y, hy, rfl⟩)
    have hz' : c⁻¹ * z ∈ cann (Real.exp (-L)) := by
      constructor <;> rw [norm_mul, norm_inv, hc, inv_one, one_mul]
      exacts [hz.1.le, hz.2.le]
    refine ⟨cplace L (c⁻¹ * z), mem_univ _, ?_⟩
    rw [hκ, cunplace_cplace hL hz', mul_inv_cancel_left₀ hc0, e]
  · intro x hx
    obtain ⟨y, hy, e⟩ := hin x hx
    exact ⟨y, by simpa using hy, e.symm⟩
  · intro x hx
    obtain ⟨y, hy, e⟩ := hout x hx
    exact ⟨y, by simpa using hy, e.symm⟩
  · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, e⟩
    have hd := hop x hx
    rcases hy with hy | hy
    · exact disjoint_left.1 P.da hd ⟨y, by simpa using hy, e.symm⟩
    · exact disjoint_left.1 P.db hd ⟨y, by simpa using hy, e.symm⟩
  · refine ⟨⟨-Real.log ‖w‖ / L, clog_mem hL (ann_sub_cann L hw)⟩, mem_univ _, ?_⟩
    rw [hκ, ← hwm]
    congr 1
    have he : -L * (-Real.log ‖w‖ / L) = Real.log ‖w‖ := by field_simp
    change c * ((Real.exp (-L * (-Real.log ‖w‖ / L)) : ℂ) * ((1 : Circle) : ℂ)) = w
    rw [he, Real.exp_log hw0, Circle.coe_one, mul_one]
    exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 hw0.ne')

theorem Good.base {L : ℝ} {κ : ClosedCode} {a : JordanRing ℂ} (G : Good L κ a.map)
    (ha : a.Jordan) : ∃ s ∈ Ioo (Real.exp (-L)) 1, cfun κ L (s : ℂ) = a.map ringMid := by
  obtain ⟨t, -, e⟩ := G.norm
  have h0 : (t : ℝ) ≠ 0 := fun h => by
    obtain ⟨y, hy, e'⟩ := G.outer (t, 1) h
    have hh : ringMid = y := ha (e.symm.trans e')
    have hy : ‖y.val‖ = 2 := hy
    rw [← hh, norm_ringMid] at hy; norm_num at hy
  have h1 : (t : ℝ) ≠ 1 := fun h => by
    obtain ⟨y, hy, e'⟩ := G.inner (t, 1) h
    have hh : ringMid = y := ha (e.symm.trans e')
    have hy : ‖y.val‖ = 1 := hy
    rw [← hh, norm_ringMid] at hy; norm_num at hy
  have ho := cunplace_open G.pos (x := (t, 1))
    ⟨lt_of_le_of_ne t.2.1 h0.symm, lt_of_le_of_ne t.2.2 h1⟩
  have hn := norm_cunplace L (t, 1)
  refine ⟨Real.exp (-L * t), ⟨hn ▸ ho.1, hn ▸ ho.2⟩, ?_⟩
  rw [← e, ← cfun_cunplace G.pos κ (t, 1)]
  congr 1
  change _ = (Real.exp (-L * t) : ℂ) * ((1 : Circle) : ℂ)
  rw [Circle.coe_one, mul_one]

theorem Good.unique {L M : ℝ} {κ ι : ClosedCode} {a : JordanRing ℂ} (G : Good L κ a.map)
    (K : Good M ι a.map) (ha : a.Jordan) : L = M ∧ κ = ι := by
  have hLM : L = M := ring_modulus_unique (G.ringPar ha) (K.ringPar ha)
  subst hLM
  obtain ⟨s, hs, es⟩ := G.base ha
  obtain ⟨t, ht, et⟩ := K.base ha
  have h := ring_closed_unique (G.ringPar ha) (K.ringPar ha)
    (ring_normalized_unique (G.ringPar ha) (K.ringPar ha) hs ht (es.trans et.symm))
  refine ⟨rfl, ContinuousMap.ext fun x => ?_⟩
  rw [← cfun_cunplace G.pos κ x, ← cfun_cunplace G.pos ι x]
  exact h (cunplace_mem G.pos x)

end CriticalFK.P335
