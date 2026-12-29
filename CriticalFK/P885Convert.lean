import CriticalFK.P597PlanDefs
import CriticalFK.P1640Scale
import CriticalFK.P551Topology

/-! P885: the change of units with free factors (space, clock, area), and its continuous
convergence when the factors converge to positive limits. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P885
open I01 P597

/-- Space multiplied by `a`, clock run at speed `m`; nothing is done for `m = 0`. -/
def unitPath (a : ℝ) (m : ℝ≥0) (γ : S12.SidePath) : S12.SidePath :=
  if h : 0 < m then ⟨_, (cadlag_mul_time γ m h).const_smul a⟩ else γ

lemma unitPath_apply (a : ℝ) {m : ℝ≥0} (h : 0 < m) (γ : S12.SidePath) (t : ℝ≥0) :
    unitPath a m γ t = a • γ (m * t) := by
  rw [unitPath, dite_eq_left h]; rfl

lemma measurable_unitPath (a : ℝ) (m : ℝ≥0) : Measurable (unitPath a m) := by
  by_cases h : 0 < m
  · apply GMCTilings.CadlagPath.measurable_of_forall_eval
    intro t
    simp only [unitPath_apply a h]
    exact (GMCTilings.CadlagPath.measurable_eval (d := 2) (m * t)).const_smul a
  · have e : unitPath a m = id := funext fun γ => by rw [unitPath, dite_eq_right h]; rfl
    rw [e]; exact measurable_id

/-- `f n x` converges to `g y` when `n → ∞` and `x → y`. -/
def Conv {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (f : ℕ → A → B) (g : A → B) : Prop :=
  ∀ y, Tendsto (fun p : ℕ × A => f p.1 p.2) (atTop ×ˢ 𝓝 y) (𝓝 (g y))

section calculus
variable {A B C D : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
  [TopologicalSpace D]

lemma Conv.of_continuous {f : A → B} (h : Continuous f) : Conv (fun _ => f) f := fun y =>
  (h.tendsto y).comp tendsto_snd

lemma Conv.prodMk {f : ℕ → A → B} {g : A → B} {f' : ℕ → A → C} {g' : A → C} (h : Conv f g)
    (h' : Conv f' g') : Conv (fun n x => (f n x,f' n x)) fun x => (g x,g' x) := fun y =>
  (h y).prodMk_nhds (h' y)

lemma Conv.comp {f : ℕ → B → C} {g : B → C} (h : Conv f g) {k : A → B} (hk : Continuous k) :
    Conv (fun n x => f n (k x)) fun x => g (k x) := fun y =>
  (h (k y)).comp (tendsto_fst.prodMk ((hk.tendsto y).comp tendsto_snd))

lemma Conv.pi {ι : Type*} {B : ι → Type*} [∀ i, TopologicalSpace (B i)]
    {f : ℕ → A → ∀ i, B i} {g : A → ∀ i, B i} (h : ∀ i, Conv (fun n x => f n x i) fun x => g x i) :
    Conv f g := fun y => tendsto_pi_nhds.2 fun i => h i y

lemma Conv.sumMap {f : ℕ → A → B} {g : A → B} (h : Conv f g) :
    Conv (fun n => Sum.map (id : C → C) (f n)) (Sum.map id g) := by
  rintro (y | y)
  · rw [nhds_inl]
    have e : (atTop : Filter ℕ) ×ˢ map (Sum.inl : C → C ⊕ A) (𝓝 y) =
        map (Prod.map id Sum.inl) (atTop ×ˢ 𝓝 y) := by rw [← prod_map_map_eq', map_id]
    rw [e, tendsto_map'_iff]
    exact (continuous_inl.tendsto y).comp tendsto_snd
  · rw [nhds_inr]
    have e : (atTop : Filter ℕ) ×ˢ map (Sum.inr : A → C ⊕ A) (𝓝 y) =
        map (Prod.map id Sum.inr) (atTop ×ˢ 𝓝 y) := by rw [← prod_map_map_eq', map_id]
    rw [e, tendsto_map'_iff]
    exact (continuous_inr.tendsto (g y)).comp (h y)

lemma conv_mul {a : ℕ → ℝ} {b : ℝ} (h : Tendsto a atTop (𝓝 b)) :
    Conv (fun n x => x * a n) fun x : ℝ => x * b := fun _ =>
  tendsto_snd.mul (h.comp tendsto_fst)

lemma conv_mul_ennreal {a : ℕ → ℝ} {b : ℝ} (h : Tendsto a atTop (𝓝 b)) (hb : 0 < b) :
    Conv (fun n x => x * ENNReal.ofReal (a n)) fun x : ℝ≥0∞ => x * ENNReal.ofReal b := fun _ =>
  ENNReal.Tendsto.mul tendsto_snd (.inr ENNReal.ofReal_ne_top)
    ((ENNReal.tendsto_ofReal h).comp tendsto_fst) (.inl (ENNReal.ofReal_pos.2 hb).ne')

end calculus

/-- The change of units is jointly continuous in the local J1 topology. -/
theorem conv_unitPath {a : ℕ → ℝ} {b : ℝ} {m : ℕ → ℝ≥0} {s : ℝ≥0} (ha : Tendsto a atTop (𝓝 b))
    (hm : Tendsto m atTop (𝓝 s)) (hs : 0 < s) :
    Conv (fun n => unitPath (a n) (m n)) (unitPath b s) := by
  intro w
  rw [GMCTilings.CadlagPath.tendsto_iff_forall_timeChange]
  intro ε hε K
  obtain ⟨B, hB, hw⟩ := P1640.path_bounded w (s * K)
  have hh : Tendsto (fun p : ℕ × S12.SidePath => p.2) (atTop ×ˢ 𝓝 w) (𝓝 w) := tendsto_snd
  rw [GMCTilings.CadlagPath.tendsto_iff_forall_timeChange] at hh
  have hi : Tendsto (fun n => (((m n)⁻¹ : ℝ≥0) : ℝ)) atTop (𝓝 ((s⁻¹ : ℝ≥0) : ℝ)) :=
    (NNReal.continuous_coe.tendsto _).comp (hm.inv₀ hs.ne')
  set c : ℝ := ((s⁻¹ : ℝ≥0) : ℝ) with hc
  have hc0 : 0 ≤ c := NNReal.coe_nonneg _
  set δ := min 1 (min (ε / (4 * (c + 1))) (ε / (4 * (|b| + 1))))
  have hδ : 0 < δ := by positivity
  have d1 : δ ≤ 1 := min_le_left _ _
  have d2 : (c + 1) * δ ≤ ε / 4 := by
    have h := (min_le_right _ _ : δ ≤ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h; linarith
  have d3 : (|b| + 1) * δ ≤ ε / 4 := by
    have h := (min_le_right _ _ : δ ≤ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h; linarith
  have s1 : Tendsto (fun n => |(((m n)⁻¹ : ℝ≥0) : ℝ) - c| * (((s * K : ℝ≥0) : ℝ) + 1)) atTop (𝓝 0) := by
    simpa using ((hi.sub_const c).abs).mul_const (((s * K : ℝ≥0) : ℝ) + 1)
  have s2 : Tendsto (fun n => |a n - b| * B) atTop (𝓝 0) := by
    simpa using ((ha.sub_const b).abs).mul_const B
  have h4 : 0 < ε / 4 := by positivity
  have hn := (s1.eventually_le_const h4).and ((s2.eventually_le_const h4).and
    ((hm.eventually_const_lt hs).and
      ((ha.abs.eventually_le_const (lt_add_one |b|)))))
  filter_upwards [hh δ hδ (s * K), hn.prod_inl (𝓝 w)] with p ⟨l,l1,l2⟩ ⟨s1,s2,hp,h2⟩
  have hp' : 0 < (m p.1)⁻¹ := inv_pos.2 hp
  let q : ℝ≥0 ≃o ℝ≥0 := (OrderIso.mulLeft₀ s hs).trans (l.trans (OrderIso.mulLeft₀ (m p.1)⁻¹ hp'))
  have hq : ∀ t, q t = (m p.1)⁻¹ * l (s * t) := fun _ => rfl
  refine ⟨GMCTilings.truncIso q K, GMCTilings.abs_truncIso_sub_le fun t ht => ?_, fun t ht => ?_⟩
  · have a1 := l1 (s * t)
    have a0 : ((s * t : ℝ≥0) : ℝ) ≤ ((s * K : ℝ≥0) : ℝ) := NNReal.coe_le_coe.2 (mul_le_mul_right ht s)
    have a2 : (l (s * t) : ℝ) ≤ ((s * K : ℝ≥0) : ℝ) + 1 := by linarith [(abs_le.1 a1).2]
    have a3 : (t : ℝ) = c * ((s * t : ℝ≥0) : ℝ) := by
      rw [hc, ← NNReal.coe_mul, inv_mul_cancel_left₀ hs.ne']
    rw [hq, NNReal.coe_mul]
    have e : (((m p.1)⁻¹ : ℝ≥0) : ℝ) * l (s * t) - t =
        ((((m p.1)⁻¹ : ℝ≥0) : ℝ) - c) * l (s * t) + c * (l (s * t) - ((s * t : ℝ≥0) : ℝ)) := by
      rw [mul_sub, ← a3]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (NNReal.coe_nonneg (l (s * t))), abs_of_nonneg hc0]
    have b1 := mul_le_mul_of_nonneg_left a2 (abs_nonneg ((((m p.1)⁻¹ : ℝ≥0) : ℝ) - c))
    have b2 := mul_le_mul_of_nonneg_left a1 hc0
    nlinarith
  · rw [GMCTilings.truncIso_apply, GMCTilings.truncFun_of_le _ ht, unitPath_apply _ hp,
      unitPath_apply _ hs, hq, mul_inv_cancel_left₀ hp.ne']
    have ht' : s * t ≤ s * K := mul_le_mul_right ht s
    have b1 := l2 (s * t) ht'
    rw [dist_eq_norm] at b1 ⊢
    rw [show a p.1 • p.2 (l (s * t)) - b • w (s * t) =
      a p.1 • (p.2 (l (s * t)) - w (s * t)) + (a p.1 - b) • w (s * t) by
        rw [smul_sub, sub_smul]; abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have b2 := mul_le_mul h2 b1 (norm_nonneg _) (by positivity)
    have b3 := mul_le_mul_of_nonneg_left (hw _ ht') (abs_nonneg (a p.1 - b))
    linarith

/-! The conversion of all coordinates: `a` is the factor of lengths, `t` of times, `v` of areas. -/

def unitNode (a t v : ℝ) (x : S12.PrimaryNode) : S12.PrimaryNode :=
  (x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1 * ENNReal.ofReal t,x.2.2.2.2.2.1 * ENNReal.ofReal v,
    unitPath a (Real.toNNReal t⁻¹) x.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2)

def unitTree (a t v : ℝ) (T : S12.PrimaryInput) : S12.PrimaryInput := fun q =>
  Sum.map id (unitNode a t v) (T q)

/-- The coordinates in `S` are durations, the others are lengths. -/
def unitParameter (S : ℕ → Prop) (a t : ℝ) (s : BlockParameter) : BlockParameter :=
  (fun i => s.1 i * if S i then t else a,fun k => unitPath a (Real.toNNReal t⁻¹) (s.2 k))

/-- Even paths are sweeps (clock `t`), odd paths are runs (clock `a`). -/
def unitReadout (a t v : ℝ) (i : ℕ) (x : BlockReadout) : BlockReadout :=
  (unitPath a (Real.toNNReal (if i % 2 = 0 then t else a)⁻¹) x.1,x.2.1 * ENNReal.ofReal v,
    (fun k => x.2.2.1 k * if k = 2 then t else if k = 3 then a else 1),x.2.2.2)

def unitPayload (a t v : ℝ) (u : BlockPayload) : BlockPayload :=
  (fun i => unitReadout a t v i (u.1 i),fun q => unitTree a t v (u.2 q))

def unitPair (S : ℕ → Prop) (a t v : ℝ) (z : Pair) : Pair :=
  (unitParameter S a t z.1,unitPayload a t v z.2)

lemma measurable_unitPair (S : ℕ → Prop) (a t v : ℝ) : Measurable (unitPair S a t v) := by
  have hn : Measurable (unitNode a t v) := by
    unfold unitNode
    exact measurable_fst.prodMk (measurable_snd.fst.prodMk (measurable_snd.snd.fst.prodMk
      (measurable_snd.snd.snd.fst.prodMk ((measurable_snd.snd.snd.snd.fst.mul_const _).prodMk
      ((measurable_snd.snd.snd.snd.snd.fst.mul_const _).prodMk
      (((measurable_unitPath _ _).comp measurable_snd.snd.snd.snd.snd.snd.fst).prodMk
        measurable_snd.snd.snd.snd.snd.snd.snd))))))
  have ht : Measurable (unitTree a t v) := Measurable.of_eval fun q =>
    (show Measurable (Sum.map (id : Unit → Unit) (unitNode a t v)) from
      measurable_id.sumMap hn).comp (measurable_pi_apply q)
  have hr : ∀ i, Measurable (unitReadout a t v i) := fun i =>
    ((measurable_unitPath _ _).comp measurable_fst).prodMk ((measurable_snd.fst.mul_const _).prodMk
      ((Measurable.of_eval fun k => ((measurable_pi_apply k).comp
        measurable_snd.snd.fst).mul_const _).prodMk measurable_snd.snd.snd))
  refine Measurable.prodMk (Measurable.prodMk ?_ ?_) (Measurable.prodMk ?_ ?_)
  · exact Measurable.of_eval fun i => ((measurable_pi_apply i).comp measurable_fst.fst).mul_const _
  · exact Measurable.of_eval fun k => (measurable_unitPath _ _).comp
      ((measurable_pi_apply k).comp measurable_fst.snd)
  · exact Measurable.of_eval fun i => (hr i).comp ((measurable_pi_apply i).comp measurable_snd.fst)
  · exact Measurable.of_eval fun q => ht.comp ((measurable_pi_apply q).comp measurable_snd.snd)

/-- Units which converge to positive units convert convergent pairs into convergent pairs. -/
theorem conv_unitPair (S : ℕ → Prop) {a t v : ℕ → ℝ} {a₀ t₀ v₀ : ℝ} (ha : Tendsto a atTop (𝓝 a₀))
    (ht : Tendsto t atTop (𝓝 t₀)) (hv : Tendsto v atTop (𝓝 v₀)) (pa : 0 < a₀) (pt : 0 < t₀)
    (pv : 0 < v₀) : Conv (fun n => unitPair S (a n) (t n) (v n)) (unitPair S a₀ t₀ v₀) := by
  have hm : ∀ {s : ℕ → ℝ} {s₀ : ℝ}, Tendsto s atTop (𝓝 s₀) → 0 < s₀ →
      Conv (fun n => unitPath (a n) (Real.toNNReal (s n)⁻¹)) (unitPath a₀ (Real.toNNReal s₀⁻¹)) :=
    fun h p => conv_unitPath ha ((continuous_real_toNNReal.tendsto _).comp (h.inv₀ p.ne'))
      (Real.toNNReal_pos.2 (inv_pos.2 p))
  have hn : Conv (fun n => unitNode (a n) (t n) (v n)) (unitNode a₀ t₀ v₀) := by
    unfold unitNode
    exact (Conv.of_continuous continuous_fst).prodMk
      ((Conv.of_continuous continuous_snd.fst).prodMk
      ((Conv.of_continuous continuous_snd.snd.fst).prodMk
      ((Conv.of_continuous continuous_snd.snd.snd.fst).prodMk
      (((conv_mul_ennreal ht pt).comp continuous_snd.snd.snd.snd.fst).prodMk
      (((conv_mul_ennreal hv pv).comp continuous_snd.snd.snd.snd.snd.fst).prodMk
      (((hm ht pt).comp continuous_snd.snd.snd.snd.snd.snd.fst).prodMk
      (Conv.of_continuous continuous_snd.snd.snd.snd.snd.snd.snd)))))))
  have hT : Conv (fun n => unitTree (a n) (t n) (v n)) (unitTree a₀ t₀ v₀) :=
    Conv.pi fun q => hn.sumMap.comp (continuous_apply q)
  have hr : ∀ i, Conv (fun n => unitReadout (a n) (t n) (v n) i) (unitReadout a₀ t₀ v₀ i) := by
    intro i
    refine Conv.prodMk (Conv.comp ?_ continuous_fst) (((conv_mul_ennreal hv pv).comp
      continuous_snd.fst).prodMk (Conv.prodMk (Conv.pi fun k => ?_)
        (Conv.of_continuous continuous_snd.snd.snd)))
    · split_ifs
      · exact hm ht pt
      · exact hm ha pa
    · refine Conv.comp (k := fun x : BlockReadout => x.2.2.1 k) (conv_mul ?_)
        ((continuous_apply k).comp continuous_snd.snd.fst)
      split_ifs
      · exact ht
      · exact ha
      · exact tendsto_const_nhds
  refine Conv.prodMk (Conv.prodMk (Conv.pi fun i => ?_) (Conv.pi fun k => ?_))
    (Conv.prodMk (Conv.pi fun i => ?_) (Conv.pi fun q => ?_))
  · refine Conv.comp (k := fun z : Pair => z.1.1 i) (conv_mul ?_)
      ((continuous_apply i).comp continuous_fst.fst)
    split_ifs
    · exact ht
    · exact ha
  · exact (hm ht pt).comp (k := fun z : Pair => z.1.2 k)
      ((continuous_apply k).comp continuous_fst.snd)
  · exact (hr i).comp (k := fun z : Pair => z.2.1 i)
      ((continuous_apply i).comp continuous_snd.fst)
  · exact hT.comp (k := fun z : Pair => z.2.2 q)
      ((continuous_apply q).comp continuous_snd.snd)

/-- With the limit factors this is the conversion of the skeleton. -/
theorem unitPair_limit (S : ℕ → Prop) {r : ℝ} (hr : 0 < r) (z : Pair) :
    unitPair S r⁻¹ r⁻¹ (r ^ 2)⁻¹ z = (convertParameter r z.1,convertPayload r z.2) := by
  have hp : ∀ γ, unitPath r⁻¹ (Real.toNNReal (r⁻¹)⁻¹) γ = convertPath r γ := fun γ => by
    ext t
    rw [inv_inv, unitPath_apply _ (Real.toNNReal_pos.2 hr), convertPath_apply r hr]
  have hd : ∀ (x : ℝ≥0∞) {s : ℝ}, 0 < s → x * ENNReal.ofReal s⁻¹ = x / ENNReal.ofReal s :=
    fun x s hs => by rw [ENNReal.ofReal_inv_of_pos hs, div_eq_mul_inv]
  have hn : unitNode r⁻¹ r⁻¹ (r ^ 2)⁻¹ = convertNode r := funext fun x => by
    simp only [unitNode, convertNode, hp, hd _ hr, hd _ (sq_pos_of_pos hr)]
  have h1 : unitParameter S r⁻¹ r⁻¹ z.1 = convertParameter r z.1 := by
    simp only [unitParameter, convertParameter, ite_self, hp, div_eq_mul_inv]
  have h2 : unitPayload r⁻¹ r⁻¹ (r ^ 2)⁻¹ z.2 = convertPayload r z.2 := by
    refine Prod.ext (funext fun i => ?_) (funext fun q => funext fun k => ?_)
    · simp only [unitPayload, convertPayload, unitReadout, convertReadout, ite_self, hp,
        hd _ (sq_pos_of_pos hr)]
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun k => ?_) rfl))
      by_cases h2 : k = 2 <;> by_cases h3 : k = 3 <;> simp [h2, h3, div_eq_mul_inv]
    · simp only [unitPayload, convertPayload, unitTree, convertTree, hn]
  rw [unitPair, h1, h2]

end CriticalFK.P885
