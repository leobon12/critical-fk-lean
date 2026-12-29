import CriticalFK.P1825Closed
import CriticalFK.P1825Pass
import CriticalFK.P1825Deep
import CriticalFK.P1825Query
import CriticalFK.P1785Entry

/-! P1825: three statements on finite maps, and the link of an entry with its payload in the limit. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1825
open I01 P559 P656 P659 S48 S08 S03
open P1294 (Labels nodeLife nodePath nodeLabels)
open P1295 (nodePerim finiteEntry finitePayload)
open P1786 (anyLabels)

/-- Finite and deterministic: an entry with the certificate and a question which fits it. -/
def Matching : Prop :=
  ∀ (k : ℕ) (x : FiniteSample k) (d : FanCaller (ST1.representative x.1.1)) (P unit κ θ ε : ℝ) (K N : ℕ) (a : S12.Address),
    1 < P → CallerValid d → Located d.disk → 0 < κ → 0 < θ → θ ≤ 1/2 → 0 < ε → a ≠ [] →
    Along x P κ θ K d d a → Clear x P κ ε (θ * κ) K N d a →
    ∀ w : Plan, w.length = K → Fit ε (nodeLabels (callerNode x d 0 1 1)) (poolLabels x d.disk) w →
      ∃ a', Matched κ θ w (callerTree x d P unit) (callerTree x (mapAsked x d.disk w) P unit) a a'

/-- First part of the certificate, at almost every sample, for all large sizes. -/
def Firmly : Prop :=
  S48.TreeExists → S48.FanTheorem → ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), IsMarkedPrimaryExtraction p →
    ∀ c : FiniteChartCode, c.Separable → ∀ (b : Fin c.blocks) (i bound : ℕ) (a : S12.Address), ∀ δ : ℝ, 0 < δ →
    ∀ᵐ z ∂limitChartMeasure p c bound, ∃ θ : ℝ, 0 < θ ∧ θ ≤ δ ∧ θ ≤ 1/2 ∧ ∃ κ : ℝ, 0 < κ ∧ ∃ K : ℕ, ∀ᶠ j in atTop,
      ∀ d, finiteEntry p c b j i z = some d → d.fresh = false → Along (p.finite j z.1).2.1 (p.scale j) κ θ K d d a

/-- Second part of the certificate. -/
def Clearly : Prop :=
  S48.TreeExists → S48.FanTheorem → ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), IsMarkedPrimaryExtraction p →
    ∀ c : FiniteChartCode, c.Separable → ∀ (b : Fin c.blocks) (i bound : ℕ) (a : S12.Address),
    ∀ᵐ z ∂limitChartMeasure p c bound, ∀ K : ℕ, ∃ N : ℕ, ∃ κ₁ : ℝ, 0 < κ₁ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₁ → ∀ ρ : ℝ, 0 < ρ →
      ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ j in atTop, ∀ d, finiteEntry p c b j i z = some d → d.fresh = false →
        Clear (p.finite j z.1).2.1 (p.scale j) κ ε ρ K N d a

/-! ### Monotonicity -/

section
variable {k : ℕ} {x : FiniteSample k}

theorem Firm.mono {P κ κ' θ : ℝ} {K K' : ℕ} {d c : FanCaller (ST1.representative x.1.1)} (hP : 0 < P)
    (h : Firm x P κ θ K d c) (hκ : κ' ≤ κ) (hK : K ≤ K') : Firm x P κ' θ K' d c where
  old := h.old
  start := h.start
  size := le_trans (by gcongr) h.size
  first := by
    obtain ⟨n, t, h1, h2, h3, h4⟩ := h.first
    exact ⟨n, t, h1, h2, h3, h4.trans_le hK⟩
  held s e he hs := by
    obtain ⟨h1, h2⟩ := h.held s e he hs
    exact ⟨le_trans (by gcongr) h1, le_trans (by gcongr) h2⟩

theorem Along.mono {P κ κ' θ : ℝ} {K K' : ℕ} {d : FanCaller (ST1.representative x.1.1)} (hP : 0 < P)
    (hκ : κ' ≤ κ) (hK : K ≤ K') : ∀ (a : List ℕ) {c}, Along x P κ θ K d c a → Along x P κ' θ K' d c a
  | [], _, h => Firm.mono hP h hκ hK
  | i :: a, c, h => by
    obtain ⟨h1, s, e, h2, h3, h4, h5⟩ := h
    refine ⟨Firm.mono hP h1 hκ hK, s, e, h2, h3, h4, ?_⟩
    split_ifs with hf
    · rw [ite_eq_left hf] at h5
      exact ⟨h5.1, hκ.trans h5.2.1, fun b hb => hκ.trans (h5.2.2 b hb)⟩
    · rw [ite_eq_right hf] at h5
      exact Along.mono hP hκ hK a h5
end

theorem Matched.congr {κ δ : ℝ} {w : Plan} {T Q Q' : S12.PrimaryInput} {a a' : S12.Address} (h : Matched κ δ w T Q a a')
    (hQ : ∀ b, b ≠ [] → Q b = Q' b) : Matched κ δ w T Q' a a' := by
  obtain ⟨h1, r, h2, h3, h4⟩ := h
  refine ⟨h1, r, h2, h3, fun n hn hn' => ?_⟩
  rw [← hQ (a'.take n) (by rw [Ne, ← List.length_eq_zero_iff, List.length_take_of_le (h1 ▸ hn')]; omega)]
  exact h4 n hn hn'

/-! ### The limit -/

section Limit
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω}

theorem link_step (hM : Matching) (hR : Firmly) (hC : Clearly) (h1 : S48.TreeExists) (h3 : S48.FanTheorem)
    (hp : IsBlockExtraction p F L) {c : FiniteChartCode} (hc : c.Separable) (b : Fin c.blocks) (i bound : ℕ)
    {a : S12.Address} (ha : a ≠ []) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ y ∂limitChartJoint p L c bound, ∃ K₀, ∀ K ≥ K₀, ∃ m : ℕ, ∀ w : Plan, w.length = K →
      ((localInput c b y).2 i).1 = false → Fit (1/((m:ℝ)+1)) ((localInput c b y).2 i).2.2.1 (own (localInput c b y).1 i) w →
        ∃ a', Matched (1/((m:ℝ)+1)) δ w (continuation c b i y) (asked (localInput c b y).1 i w) a a' := by
  have hm : ∀ j, Measurable (finiteJointAt p F c j) :=
    P1289.FiniteReaders_of P967.readout_borel P967.cut_borel P505.FiniteFanRealization_of Ω p F L hp c hc
  have cu : Continuous fun y : BlockJoint c => (localInput c b y).1 := by unfold localInput; fun_prop
  have ce : Continuous fun y : BlockJoint c => (localInput c b y).2 i := by
    unfold localInput
    exact (continuous_apply i).comp ((continuous_apply (some b)).comp
      (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))
  have cT : Continuous fun y : BlockJoint c => continuation c b i y := P1294.continuous_continuation c b i
  have cQ : ∀ w : Plan, Continuous fun u : BlockPayload => asked u i w := fun w => by unfold asked payloadTree; fun_prop
  have cl : Continuous fun y : BlockJoint c => ((localInput c b y).2 i).2.2.1 :=
    (by fun_prop : Continuous fun e : EntryMode => e.2.2.1).comp ce
  have co : Continuous fun y : BlockJoint c => own (localInput c b y).1 i :=
    P1786.continuous_anyLabels.comp ((continuous_apply []).comp ((cQ []).comp cu))
  let O : Plan → ℕ → Set (BlockJoint c) := fun w m => {y | ((localInput c b y).2 i).1 = false} ∩
    {y | Fit (1/((m:ℝ)+1)) ((localInput c b y).2 i).2.2.1 (own (localInput c b y).1 i) w}
  let C : Plan → ℕ → S12.Address → Set (BlockJoint c) := fun w m a' =>
    {y | Matched (1/((m:ℝ)+1)) δ w (continuation c b i y) (asked (localInput c b y).1 i w) a a'}
  have hle : ∀ {m m' : ℕ}, m ≤ m' → 1/((m':ℝ)+1) ≤ 1/((m:ℝ)+1) := fun {m m'} h =>
    one_div_le_one_div_of_le (by positivity) (by have : (m:ℝ) ≤ m' := by exact_mod_cast h
                                                 linarith)
  have hO : ∀ w m, IsOpen (O w m) := fun w m =>
    ((isOpen_discrete {false}).preimage (continuous_fst.comp ce)).inter (open_fit cl co _ w)
  have hCl : ∀ w m a', IsClosed (C w m a') := fun w m a' =>
    (closed_matched (1/((m:ℝ)+1)) δ w a a').preimage (cT.prodMk ((cQ w).comp cu))
  have mono : ∀ w, Monotone (Sound O C w) := by
    intro w m m' hmm y hy
    rw [mem_sound] at hy ⊢
    rintro ⟨h1, h2⟩
    obtain ⟨a', h⟩ := hy ⟨h1, h2.mono (hle hmm)⟩
    exact ⟨a', h.mono (hle hmm) le_rfl⟩
  have tight : ∀ w m (η : ℝ≥0∞), 0 < η → ∃ B : Finset S12.Address, ∀ᶠ j in atTop, finiteChartMeasure p c bound j
      {z | finiteJointAt p F c j z ∈ O w m ∧ finiteJointAt p F c j z ∈ ⋃ a, C w m a ∧ ∀ a ∈ B, finiteJointAt p F c j z ∉ C w m a} ≤ η := by
    intro w m η hη
    obtain ⟨B, hB⟩ := deep_tight hp c b bound i (windowsCode (w.map (·.1))) a.length (show 0 < 1/((m:ℝ)+1) by positivity) hη
    refine ⟨B, hB.mono fun j hj => (measure_mono fun z hz => ?_).trans hj⟩
    obtain ⟨-, h2, h3⟩ := hz
    obtain ⟨a', h2⟩ := mem_iUnion.1 h2
    refine ⟨a', h2.1, fun h => h3 a' h h2, fun l hl hl' => ?_⟩
    obtain ⟨r, -, -, h4⟩ := h2.2
    obtain ⟨v, v', -, e2, -, -, -, e6⟩ := h4 l hl hl'
    have e2 : payloadTree (finitePayload p F c b j z) i (windowsCode (w.map (·.1)) + 1) (a'.take l) = .inr v' := e2
    rw [e2]; exact e6
  have hf : ∀ᵐ z ∂limitChartMeasure p c bound, ∃ K₀, ∀ K ≥ K₀, ∃ m, ∀ᶠ j in atTop, ∀ w, w.length = K →
      finiteJointAt p F c j z ∈ Sound O C w m := by
    filter_upwards [hR h1 h3 Ω p hp.1 c hc b i bound a δ hδ, hC h1 h3 Ω p hp.1 c hc b i bound a, P1785.fine_ae h1 h3 hp.1 c bound]
      with z ⟨θ, t1, t2, t3, κ, k1, K₀, h5⟩ h6 hz
    refine ⟨K₀, fun K hK => ?_⟩
    obtain ⟨N, κ₁, k2, h6⟩ := h6 K
    have k3 : 0 < min κ κ₁ := lt_min k1 k2
    obtain ⟨ε, e1, h6⟩ := h6 _ k3 (min_le_right _ _) (θ * min κ κ₁) (by positivity)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min e1 k3)
    refine ⟨m, ?_⟩
    filter_upwards [h5, h6, hz.real, hp.1.1.1.eventually_gt_atTop 1] with j g1 g2 g3 g4 w hw
    rw [mem_sound]
    rintro ⟨hflag, hfit⟩
    obtain ⟨d, hd, hdf⟩ := P1295.mode_entry p F c b j i z hflag
    obtain ⟨v1, v2, v3⟩ := entry_question F (hz.bit j) g3 hd hdf
    have hA := Along.mono (by linarith) (min_le_left κ κ₁) hK a (g1 d hd hdf)
    have hF : Firm (p.finite j z.1).2.1 (p.scale j) (min κ κ₁) θ K d d := by
      obtain ⟨n, a, rfl⟩ := List.exists_cons_of_ne_nil ha
      exact hA.1
    have hpos : 0 < d.disk.filling.1 := by
      have := hF.size
      have h7 : 0 < min κ κ₁ * p.scale j := by have := hp.1.1.2.1 j; positivity
      have : (0:ℝ) < d.disk.filling.1 := by linarith
      exact_mod_cast this
    obtain ⟨v3, v4⟩ := v3 hpos
    have q1 : (localInput c b (finiteJointAt p F c j z)).1 = finitePayload p F c b j z := rfl
    have q2 : ((localInput c b (finiteJointAt p F c j z)).2 i).2.2.1 = nodeLabels (callerNode (p.finite j z.1).2.1 d 0 1 1) := by
      change (((finiteEntry p c b j i z).map (callerMode (p.finite j z.1).2.1)).getD freshMode).2.2.1 = _
      rw [hd, Option.map_some, Option.getD_some, callerMode]
      simp only [hdf]; rfl
    have q3 : continuation c b i (finiteJointAt p F c j z) = callerTree (p.finite j z.1).2.1 d (p.scale j) (pairAreaUnit (p.scale j)) := by
      rw [P1295.finite_continuation, hd]; rfl
    have hfit : Fit (1/((m:ℝ)+1)) ((localInput c b (finiteJointAt p F c j z)).2 i).2.2.1
      (own (localInput c b (finiteJointAt p F c j z)).1 i) w := hfit
    rw [q1, q2, v4] at hfit
    obtain ⟨a', h⟩ := hM _ (p.finite j z.1).2.1 d (p.scale j) (pairAreaUnit (p.scale j)) (min κ κ₁) θ ε K N a g4 v1 v2 k3 t1 t3 e1 ha hA
      (g2 d hd hdf) w hw (hfit.mono (hm.le.trans (min_le_left _ _)))
    refine ⟨a', ?_⟩
    change Matched _ _ w (continuation c b i (finiteJointAt p F c j z)) (asked (finitePayload p F c b j z) i w) a a'
    rw [q3]
    exact (h.mono (hm.le.trans (min_le_right _ _)) t2).congr fun b hb => (v3 w b hb).symm
  filter_upwards [pass hp hm bound (fun w : Plan => w.length) hO hCl mono tight hf] with y ⟨K₀, hy⟩
  refine ⟨K₀, fun K hK => ?_⟩
  obtain ⟨m, hy⟩ := hy K hK
  refine ⟨m, fun w hw h1 h2 => ?_⟩
  obtain ⟨a', h⟩ := mem_sound.1 (hy w hw) ⟨h1, h2⟩
  exact ⟨a', h⟩

/-- **The link**, for almost every joint record. -/
theorem link_ae (hM : Matching) (hR : Firmly) (hC : Clearly) (h1 : S48.TreeExists) (h3 : S48.FanTheorem) :
    OnOld fun i u e T => Link i u e T := by
  intro Ω _ p F L hp c hc b i
  refine Measure.ae_sum_iff.2 fun bound => ?_
  have h : ∀ (a : S12.Address) (n : ℕ), a ≠ [] → ∀ᵐ y ∂limitChartJoint p L c bound, ∃ K₀, ∀ K ≥ K₀, ∃ m : ℕ, ∀ w : Plan, w.length = K →
      ((localInput c b y).2 i).1 = false → Fit (1/((m:ℝ)+1)) ((localInput c b y).2 i).2.2.1 (own (localInput c b y).1 i) w →
        ∃ a', Matched (1/((m:ℝ)+1)) (1/((n:ℝ)+1)) w (continuation c b i y) (asked (localInput c b y).1 i w) a a' :=
    fun a n ha => link_step hM hR hC h1 h3 hp hc b i bound ha (by positivity)
  filter_upwards [ae_all_iff.2 fun a => ae_all_iff.2 fun n => ae_all_iff.2 fun ha => h a n ha] with y hy hflag a ha δ hδ
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  obtain ⟨K₀, hK⟩ := hy a n ha
  refine ⟨K₀, fun K hK' => ?_⟩
  obtain ⟨m, hm⟩ := hK K hK'
  refine ⟨1/((m:ℝ)+1), by positivity, 1/((m:ℝ)+1), by positivity, fun w hw hf => ?_⟩
  obtain ⟨a', h⟩ := hm w hw hflag hf
  exact ⟨a', h.mono le_rfl hn.le⟩
end Limit
end CriticalFK.P1825
