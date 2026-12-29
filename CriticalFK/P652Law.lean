import CriticalFK.P652Build
import CriticalFK.P652Rim
import CriticalFK.P652Dense

/-! P652: if every question (disk, target) has an answer, the recursion of `P652Build` is a fan. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P652
open S48 P908

instance world_prob [IsProbabilityMeasure unitLaw] : IsProbabilityMeasure worldLaw := by unfold worldLaw; infer_instance

/-- The uniform of one address may be integrated out, if nothing else depends on it. -/
theorem one_free [IsProbabilityMeasure unitLaw] (a : List ℕ) {H : World → unitInterval → ℝ≥0∞} (hH : Measurable (Function.uncurry H))
    (hi : ∀ q U s t, H (q, Function.update U a s) t = H (q, U) t) :
    ∫⁻ z, H z (z.2 a) ∂worldLaw = ∫⁻ z, (∫⁻ t, H z t ∂(volume : Measure unitInterval)) ∂worldLaw := by
  have m1 : Measurable fun z : World => H z (z.2 a) :=
    hH.comp (measurable_id.prodMk ((measurable_pi_apply a).comp measurable_snd))
  have m2 : Measurable fun z : World => ∫⁻ t, H z t := hH.lintegral_prod_right'
  unfold worldLaw
  rw [lintegral_prod _ m1.aemeasurable, lintegral_prod _ m2.aemeasurable]
  refine lintegral_congr fun q => ?_
  have m3 : Measurable fun U : List ℕ → unitInterval => H (q, U) (U a) := m1.comp measurable_prodMk_left
  have e := P660.resample_one (volume : Measure unitInterval) a
  have mu := P660.measurable_update (X := unitInterval) a
  calc ∫⁻ U, H (q, U) (U a) ∂Measure.infinitePi (fun _ : List ℕ => (volume : Measure unitInterval))
      = ∫⁻ U, H (q, U) (U a) ∂((Measure.infinitePi fun _ : List ℕ => (volume : Measure unitInterval)).prod volume).map
          (fun p => Function.update p.1 a p.2) := by rw [e]
    _ = ∫⁻ p, H (q, Function.update p.1 a p.2) (Function.update p.1 a p.2 a)
          ∂((Measure.infinitePi fun _ : List ℕ => (volume : Measure unitInterval)).prod volume) := lintegral_map m3 mu
    _ = ∫⁻ p, H (q, p.1) p.2 ∂((Measure.infinitePi fun _ : List ℕ => (volume : Measure unitInterval)).prod volume) :=
        lintegral_congr fun p => by rw [Function.update_self, hi]
    _ = _ := lintegral_prod _ (hH.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).aemeasurable

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {f : (LoopDisk × ℝ) → unitInterval → Ω} (w : Option (ℝ × ℝ))

theorem quest_update {r a : List ℕ} (h : r.length ≤ a.length) (q : LoopDisk × P660.Marks) (U : List ℕ → unitInterval) (s : unitInterval) :
    quest T f w r (q, Function.update U a s) = quest T f w r (q, U) :=
  quest_congr T f w r fun c hc => Function.update_of_ne (fun e => by subst e; omega) _ _

theorem node_update {b a : List ℕ} (h : b.length ≤ a.length) (hn : b ≠ a) (q : LoopDisk × P660.Marks) (U : List ℕ → unitInterval)
    (s : unitInterval) : (fan T f w).node (q, Function.update U a s) b = (fan T f w).node (q, U) b := by
  change f (quest T f w b.reverse (q, Function.update U a s)).2 (Function.update U a s b) = _
  rw [quest_update w (by simpa using h), Function.update_of_ne hn]
  rfl

/-- The samples of one generation are drawn independently. -/
theorem draw_all [IsProbabilityMeasure unitLaw] (hT : IsDiskTree T) (hf : Measurable (Function.uncurry f))
    {κ : Kernel (LoopDisk × ℝ) Ω} (hκ : ∀ q, κ q = volume.map (f q)) {B : List ℕ → Set Ω} (hB : ∀ a, MeasurableSet (B a)) (d : ℕ)
    (S : Finset (List ℕ)) : (∀ a ∈ S, a.length = d) → ∀ G : World → ℝ≥0∞, Measurable G →
      (∀ a ∈ S, ∀ q U s, G (q, Function.update U a s) = G (q, U)) →
      ∫⁻ z, G z * ∏ a ∈ S, (B a).indicator 1 ((fan T f w).node z a) ∂worldLaw =
        ∫⁻ z, G z * ∏ a ∈ S, κ (quest T f w a.reverse z).2 (B a) ∂worldLaw := by
  have mκ : ∀ a, Measurable fun z => κ (quest T f w a.reverse z).2 (B a) := fun a =>
    (Kernel.measurable_coe κ (hB a)).comp (measurable_quest w hT hf a.reverse).snd
  have mi : ∀ a, Measurable fun z => (B a).indicator (1 : Ω → ℝ≥0∞) ((fan T f w).node z a) := fun a =>
    (measurable_one.indicator (hB a)).comp (measurable_node w hT hf a)
  induction S using Finset.induction_on with
  | empty => intro _ G _ _; simp
  | insert a S ha ih =>
    intro hS G hG hi
    have hla : a.length = d := hS a (Finset.mem_insert_self _ _)
    have hlS : ∀ b ∈ S, b.length = d := fun b hb => hS b (Finset.mem_insert_of_mem hb)
    have h1 := ih hlS (fun z => G z * (B a).indicator 1 ((fan T f w).node z a)) (hG.mul (mi a)) fun b hb q U s => by
      have hba : a ≠ b := fun e => ha (e ▸ hb)
      rw [hi b (Finset.mem_insert_of_mem hb), node_update w (by rw [hla, hlS b hb]) hba]
    let H : World → unitInterval → ℝ≥0∞ := fun z t =>
      (G z * ∏ b ∈ S, κ (quest T f w b.reverse z).2 (B b)) * (B a).indicator 1 (f (quest T f w a.reverse z).2 t)
    have mq : Measurable fun p : World × unitInterval => f (quest T f w a.reverse p.1).2 p.2 :=
      hf.comp (((measurable_quest w hT hf a.reverse).snd.comp measurable_fst).prodMk measurable_snd)
    have mP : Measurable fun z => G z * ∏ b ∈ S, κ (quest T f w b.reverse z).2 (B b) := hG.mul (Finset.measurable_fun_prod S fun b _ => mκ b)
    have mH : Measurable (Function.uncurry H) :=
      (mP.comp measurable_fst).mul ((measurable_one.indicator (hB a)).comp mq)
    have h2 := one_free a mH fun q U s t => by
      simp only [H]
      rw [hi a (Finset.mem_insert_self _ _), quest_update w (by simp)]
      congr 2
      exact Finset.prod_congr rfl fun b hb => by rw [quest_update w (by rw [List.length_reverse, hla, hlS b hb])]
    calc ∫⁻ z, G z * ∏ b ∈ insert a S, (B b).indicator 1 ((fan T f w).node z b) ∂worldLaw
        = ∫⁻ z, (G z * (B a).indicator 1 ((fan T f w).node z a)) * ∏ b ∈ S, (B b).indicator 1 ((fan T f w).node z b) ∂worldLaw :=
          lintegral_congr fun z => by rw [Finset.prod_insert ha, mul_assoc]
      _ = ∫⁻ z, H z (z.2 a) ∂worldLaw := by
          rw [h1]; exact lintegral_congr fun z => mul_right_comm _ _ _
      _ = ∫⁻ z, (∫⁻ t, H z t ∂(volume : Measure unitInterval)) ∂worldLaw := h2
      _ = _ := lintegral_congr fun z => by
          have mfz : Measurable (f (quest T f w a.reverse z).2) := hf.comp measurable_prodMk_left
          have mI : Measurable fun t => (B a).indicator (1 : Ω → ℝ≥0∞) (f (quest T f w a.reverse z).2 t) :=
            (measurable_one.indicator (hB a)).comp mfz
          have e : ∫⁻ t, (B a).indicator (1 : Ω → ℝ≥0∞) (f (quest T f w a.reverse z).2 t) = κ (quest T f w a.reverse z).2 (B a) := by
            rw [hκ, ← lintegral_map (measurable_one.indicator (hB a)) mfz, lintegral_indicator_one (hB a)]
          simp only [H]
          rw [lintegral_const_mul _ mI, e, Finset.prod_insert ha, mul_assoc, mul_comm (∏ b ∈ S, _)]

/-- **The recursion is a fan.** -/
theorem fan_isFan (hT : IsDiskTree T) (hF : TargetFree T) (hw : ∀ p, w = some p → 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1)
    (hf : Measurable (Function.uncurry f)) (ha : ∀ q s, ask T (f q s) = q) (hu : ∀ q s, Usable (T.path (f q s)))
    {κ : Kernel (LoopDisk × ℝ) Ω} (hR : IsRedraw T κ) (hκ : ∀ q, κ q = volume.map (f q)) : IsFan (fan T f w) := by
  have pu : IsProbabilityMeasure unitLaw := P660.unit_prob hT
  have hn := measurable_node (f := f) w hT hf
  have hd : ∀ z : World, T.disk ((fan T f w).node z []) = z.1.1 := fun z => congrArg Prod.fst (ha _ _)
  refine ⟨hT, hF, hw, world_prob, hn, measurable_fst.snd, ?_, ?_, ?_, κ, hR, ?_⟩
  · have e : (fun z => (T.disk ((fan T f w).node z []), (fan T f w).marks z)) = Prod.fst := funext fun z => Prod.ext (hd z) rfl
    rw [e]
    change worldLaw.map Prod.fst = _
    unfold worldLaw
    rw [Measure.map_fst_prod, measure_univ, one_smul]
    rfl
  · exact Eventually.of_forall fun z a i => fan_gives w hu ha z a i
  · have h1 : ∀ᵐ z ∂worldLaw, ∀ b u v, 0 ≤ u → u < v → v ≤ 1 → ∃ n, z.1.2 b (n + 1) ∈ Ioo u v :=
      Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae marks_dense)
    filter_upwards [h1] with z hz a
    obtain ⟨h2, h3, h4⟩ := window_rim (fan T f w) hw z a
    exact fan_aims w hu ha z a (hz _ _ _ h2 h3 h4)
  · intro d S A B hS hA hB past
    have mp : Measurable past := (Measurable.of_eval fun a : {a : List ℕ // a.length < d} => hn a.1).prodMk ((hT.2.1.comp (hn [])).prodMk measurable_fst.snd)
    have hpi : ∀ a ∈ S, ∀ q U s, past (q, Function.update U a s) = past (q, U) := fun a haS q U s => by
      refine Prod.ext (funext fun b => ?_) (Prod.ext ?_ rfl)
      · have h1 := hS a haS
        have h2 := b.2
        exact node_update w (by omega) (fun e => by rw [e] at h2; omega) q U s
      · change T.disk ((fan T f w).node _ []) = T.disk ((fan T f w).node _ [])
        rw [hd, hd]
    have key := draw_all w hT hf hκ hB d S hS (fun z => (past ⁻¹' A).indicator 1 z) (measurable_one.indicator (mp hA)) fun a haS q U s => by
      by_cases h : past (q, U) ∈ A
      · rw [indicator_of_mem (show (q, U) ∈ past ⁻¹' A from h),
          indicator_of_mem (show (q, Function.update U a s) ∈ past ⁻¹' A by rw [mem_preimage, hpi a haS]; exact h)]; rfl
      · rw [indicator_of_notMem (show (q, U) ∉ past ⁻¹' A from h),
          indicator_of_notMem (show (q, Function.update U a s) ∉ past ⁻¹' A by rw [mem_preimage, hpi a haS]; exact h)]
    have mE : MeasurableSet {z : World | ∀ a ∈ S, (fan T f w).node z a ∈ B a} := by
      have : {z : World | ∀ a ∈ S, (fan T f w).node z a ∈ B a} = ⋂ a ∈ S, (fun z => (fan T f w).node z a) ⁻¹' B a := by ext z; simp
      rw [this]; exact S.measurableSet_biInter fun a _ => hn a (hB a)
    refine Eq.trans ?_ (key.trans ?_)
    · change worldLaw _ = _
      rw [← lintegral_indicator_one ((mp hA).inter mE)]
      refine lintegral_congr fun z => ?_
      by_cases h1 : z ∈ past ⁻¹' A
      · rw [indicator_of_mem h1 (1 : World → ℝ≥0∞)]
        by_cases h2 : ∀ a ∈ S, (fan T f w).node z a ∈ B a
        · rw [indicator_of_mem (show z ∈ past ⁻¹' A ∩ {z : World | ∀ a ∈ S, (fan T f w).node z a ∈ B a} from ⟨h1, h2⟩), Finset.prod_eq_one fun a h => indicator_of_mem (h2 a h) _]
          simp
        · rw [indicator_of_notMem (fun h => h2 h.2)]
          push Not at h2
          obtain ⟨a, h3, h4⟩ := h2
          rw [Finset.prod_eq_zero h3 (indicator_of_notMem h4 _), mul_zero]
      · rw [indicator_of_notMem h1, indicator_of_notMem (fun h => h1 h.1), zero_mul]
    · change _ = ∫⁻ z in past ⁻¹' A, _ ∂worldLaw
      rw [← lintegral_indicator (mp hA)]
      refine lintegral_congr fun z => ?_
      have e : ∀ a, ask T ((fan T f w).node z a) = (quest T f w a.reverse z).2 := fun a => ha _ _
      by_cases h1 : z ∈ past ⁻¹' A
      · rw [indicator_of_mem h1, indicator_of_mem h1]; simp only [e]; exact one_mul _
      · rw [indicator_of_notMem h1, indicator_of_notMem h1, zero_mul]

end CriticalFK.P652
#print axioms CriticalFK.P652.fan_isFan
