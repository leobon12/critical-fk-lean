import CriticalFK.P756Agree
import CriticalFK.P756Density
import CriticalFK.P756Class
import CriticalFK.P471Stops

/-! Transfer of the marked jump disks up to a fixed time. The selectors and the events are
arbitrary measurable functions of the path stopped at that time. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P756
open S07 P145

abbrev Mark := ℝ≥0 × Side

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → CriticalBranch} {n : ℕ}

def pay (X : Ω → CriticalBranch) (p : CornerPath → Fin n → Mark) (f : Fin n → S05.D → ℝ≥0∞)
    (ω : Ω) : ℝ≥0∞ := ∏ i, branchJumpPayload (X ω) (p (branchPath (X ω)) i) (f i)

def ker (X : Ω → CriticalBranch) (p : CornerPath → Fin n → Mark) (f : Fin n → S05.D → ℝ≥0∞)
    (ω : Ω) : ℝ≥0∞ := ∏ i, branchJumpKernel (X ω) (p (branchPath (X ω)) i) (f i)

theorem aem_path (hX : AEMeasurable X μ) : AEMeasurable (fun ω => branchPath (X ω)) μ :=
  measurable_branchPath.comp_aemeasurable hX

theorem aem_pay (hX : AEMeasurable X μ) {p : CornerPath → Fin n → Mark} (hp : Measurable p)
    {f : Fin n → S05.D → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) : AEMeasurable (pay X p f) μ := by
  refine Finset.aemeasurable_fun_prod _ fun i _ => ?_
  have hq : Measurable fun v => p v i := measurable_pi_iff.1 hp i
  have m3 : Measurable fun e : S05.E => ((e.lifetime, e.lengths) : CornerPath) :=
    P231.measurable_parts.snd.snd.fst.prodMk P231.measurable_parts.snd.fst
  have m4 : Measurable fun e : S05.E =>
      ((p (e.lifetime, e.lengths) i).1, S07.toBool (p (e.lifetime, e.lengths) i).2) :=
    (hq.comp m3).fst.prodMk ((measurable_from_top (f := S07.toBool)).comp (hq.comp m3).snd)
  exact ((P104.measurable_payload m4 (hf i)).comp P231.measurable_explore).comp_aemeasurable hX

theorem aem_ker (hX : AEMeasurable X μ) {p : CornerPath → Fin n → Mark} (hp : Measurable p)
    {f : Fin n → S05.D → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) : AEMeasurable (ker X p f) μ := by
  refine Finset.aemeasurable_fun_prod _ fun i _ => ?_
  have hq : Measurable fun v => p v i := measurable_pi_iff.1 hp i
  have h1 : Measurable fun s : ℝ => ∫⁻ d, f i d ∂S05.K 2 s :=
    (Measure.measurable_lintegral (hf i)).comp (P101.measurable_K (Or.inr rfl))
  have h3 : ∀ a, Measurable fun v : CornerPath => sideJump v a (p v i).1 := fun a =>
    (measurable_sideJump_joint a).comp (measurable_id.prodMk hq.fst)
  have h6 : Measurable fun v : CornerPath => sideJump v (p v i).2 (p v i).1 := by
    have h4 : (fun v : CornerPath => sideJump v (p v i).2 (p v i).1) =
        fun v => if (p v i).2 = .left then sideJump v .left (p v i).1
          else sideJump v .right (p v i).1 := by
      funext v
      rcases h5 : (p v i).2 with _ | _ <;> simp
    rw [h4]
    exact Measurable.ite (hq.snd (measurableSet_singleton _)) (h3 _) (h3 _)
  exact (h1.comp h6.abs).comp_aemeasurable (aem_path hX)

omit [MeasurableSpace Ω] in
theorem pay_le {p : CornerPath → Fin n → Mark} {f : Fin n → S05.D → ℝ≥0∞}
    (h1 : ∀ i d, f i d ≤ 1) (ω : Ω) : pay X p f ω ≤ 1 :=
  Finset.prod_le_one fun i _ => P104.payload_le _ _ (h1 i)

omit [MeasurableSpace Ω] in
theorem ker_le {p : CornerPath → Fin n → Mark} {f : Fin n → S05.D → ℝ≥0∞}
    (h1 : ∀ i d, f i d ≤ 1) (ω : Ω) : ker X p f ω ≤ 1 :=
  Finset.prod_le_one fun i _ => by
    refine (lintegral_mono (h1 i)).trans ?_
    rw [lintegral_one]; exact P101.K_le (Or.inr rfl) _

/-- The law on a sample space gives the law on its image. -/
theorem full_map_back {Y : Type} [MeasurableSpace Y] {g : Ω → Y} {Z : Y → CriticalBranch}
    (hg : AEMeasurable g μ) (hZ : AEMeasurable Z (μ.map g))
    (h : FullMarkedLaw μ fun ω => Z (g ω)) : FullMarkedLaw (μ.map g) Z := by
  intro n p hp hi f hf hfi hf1 A hA hj
  have hN : NullMeasurableSet ((fun y => branchPath (Z y)) ⁻¹' A) (μ.map g) :=
    (aem_path hZ).nullMeasurable hA
  have h3 := h n p hp hi f hf hfi hf1 A hA hj
  exact (P104.setLIntegral_map_ae hg hN (aem_pay hZ hp hf)).2.trans
    (h3.trans (P104.setLIntegral_map_ae hg hN (aem_ker hZ hp hf)).2.symm)

theorem measurable_mark_eq {T : Type*} [MeasurableSpace T] {g h : T → Mark}
    (hg : Measurable g) (hh : Measurable h) : MeasurableSet {x | g x = h x} := by
  have e : {x | g x = h x} = {x | (g x).1 = (h x).1} ∩
      (({x | (g x).2 = .left} ∩ {x | (h x).2 = .left}) ∪
        ({x | (g x).2 = .right} ∩ {x | (h x).2 = .right})) := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_union, Prod.ext_iff]
    cases (g x).2 <;> cases (h x).2 <;> simp
  rw [e]
  exact (measurableSet_eq_fun hg.fst hh.fst).inter
    (((hg.snd (measurableSet_singleton _)).inter (hh.snd (measurableSet_singleton _))).union
      ((hg.snd (measurableSet_singleton _)).inter (hh.snd (measurableSet_singleton _))))

theorem measurable_inj {T : Type*} [MeasurableSpace T] {g : T → Fin n → Mark}
    (hg : Measurable g) : MeasurableSet {x | Function.Injective (g x)} := by
  have e : {x | Function.Injective (g x)} =
      ⋂ i, ⋂ j, {x | g x i = g x j → i = j} := by
    ext x; simp [Function.Injective]
  rw [e]
  refine .iInter fun i => .iInter fun j => ?_
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, imp_false]
    exact (measurable_mark_eq (measurable_pi_iff.1 hg i) (measurable_pi_iff.1 hg j)).compl

/-- The selected jumps of the path up to `T` are different actual jumps. -/
def Jumps (T : ℝ≥0) (P : RawPath → Fin n → Mark) : Set CornerPath :=
  {v | Function.Injective (P (stopPath T v.2)) ∧
    ∀ i, IsJump v (P (stopPath T v.2) i) ∧ (P (stopPath T v.2) i).1 ≤ T}

theorem measurable_Jumps (T : ℝ≥0) {P : RawPath → Fin n → Mark} (hP : Measurable P) :
    MeasurableSet (Jumps T P) := by
  have hs : Measurable fun v : CornerPath => P (stopPath T v.2) :=
    hP.comp ((measurable_stopPath T).comp measurable_snd)
  have e : Jumps T P = {v | Function.Injective (P (stopPath T v.2))} ∩
      ⋂ i, ({v | IsJump v (P (stopPath T v.2) i)} ∩ {v | (P (stopPath T v.2) i).1 ≤ T}) := by
    ext v; simp [Jumps]
  rw [e]
  exact (measurable_inj hs).inter (.iInter fun i =>
    (measurable_isJump measurable_id (measurable_pi_iff.1 hs i)).inter
      (measurableSet_le (measurable_pi_iff.1 hs i).fst measurable_const))

def Sel (T : ℝ≥0) (ε : ℝ) (P : RawPath → Fin n → Mark) (A : Set RawPath) : Set CornerPath :=
  Big T ε ∩ ({v | stopPath T v.2 ∈ A} ∩ Jumps T P)

theorem measurable_Sel (T : ℝ≥0) (ε : ℝ) {P : RawPath → Fin n → Mark} (hP : Measurable P)
    {A : Set RawPath} (hA : MeasurableSet A) : MeasurableSet (Sel T ε P A) :=
  (measurable_Big T ε).inter
    ((((measurable_stopPath T).comp measurable_snd) hA).inter (measurable_Jumps T hP))

/-- The marked law for selectors which are injective on the event only. -/
theorem full_on (hX : AEMeasurable X μ) (hF : FullMarkedLaw μ X)
    {p : CornerPath → Fin n → Mark} (hp : Measurable p)
    {f : Fin n → S05.D → ℝ≥0∞} (hf : ∀ i, Measurable (f i))
    (hfi : ∀ i, S05.RootInvariant 2 (f i)) (hf1 : ∀ i d, f i d ≤ 1)
    {A : Set CornerPath} (hA : MeasurableSet A)
    (hj : ∀ v ∈ A, Function.Injective (p v) ∧ ∀ i, IsJump v (p v i)) :
    ∫⁻ ω in (fun ω => branchPath (X ω)) ⁻¹' A, pay X p f ω ∂μ =
      ∫⁻ ω in (fun ω => branchPath (X ω)) ⁻¹' A, ker X p f ω ∂μ := by
  let p' : CornerPath → Fin n → Mark := fun v =>
    if Function.Injective (p v) then p v else fun i => (((i : ℕ) : ℝ≥0), .left)
  have hp' : Measurable p' := Measurable.ite (measurable_inj hp) hp measurable_const
  have hi : ∀ v, Function.Injective (p' v) := fun v => by
    by_cases h : Function.Injective (p v)
    · simp only [p', h, ite_true]
    · simp only [p', h, ite_false]
      exact fun i j e => Fin.ext (Nat.cast_injective (congrArg Prod.fst e))
  have he : ∀ v ∈ A, p' v = p v := fun v hv => ite_eq_left (hj v hv).1
  have h := hF n p' hp' hi f hf hfi hf1 A hA fun v hv i => by
    rw [he v hv]; exact (hj v hv).2 i
  have hN : NullMeasurableSet ((fun ω => branchPath (X ω)) ⁻¹' A) μ :=
    (aem_path hX).nullMeasurable hA
  have c1 : ∀ ω ∈ (fun ω => branchPath (X ω)) ⁻¹' A, pay X p' f ω = pay X p f ω :=
    fun ω hω => by unfold pay; rw [he _ hω]
  have c2 : ∀ ω ∈ (fun ω => branchPath (X ω)) ⁻¹' A, ker X p' f ω = ker X p f ω :=
    fun ω hω => by unfold ker; rw [he _ hω]
  have r1 := lintegral_congr_ae ((ae_restrict_iff'₀ hN).2 (ae_of_all μ c1))
  have r2 := lintegral_congr_ae ((ae_restrict_iff'₀ hN).2 (ae_of_all μ c2))
  exact r1.symm.trans (Eq.trans h r2)

/-- What a near branch reads. -/
theorem Near.read {q : ℝ} {T : ℝ≥0} {b b' : CriticalBranch} (h : Near q T b b')
    (hb : (T : ℝ≥0∞) < (branchPath b).1) (ε : ℝ) (P : RawPath → Fin n → Mark) (A : Set RawPath) :
    (branchPath b' ∈ Big T ε ↔ branchPath b ∈ Big T ε) ∧
    (branchPath b' ∈ Sel T ε (fun w => P (shiftPath (-(q, -q)) w))
        ((shiftPath (-(q, -q))) ⁻¹' A) ↔ branchPath b ∈ Sel T ε P A) ∧
    P (shiftPath (-(q, -q)) (stopPath T (branchPath b').2)) =
      P (stopPath T (branchPath b).2) := by
  have hs : shiftPath (-(q, -q)) (stopPath T (branchPath b').2) = stopPath T (branchPath b).2 := by
    rw [h.shift]; exact shift_shift _ _
  have hper : perimeter (branchPath b') T = perimeter (branchPath b) T := by
    have e := congrFun (congrArg Subtype.val h.shift) T
    change (branchPath b').2.val (min T T) = (q, -q) + (branchPath b).2.val (min T T) at e
    rw [min_self] at e
    unfold perimeter
    rw [e]
    change q + _ + (-q + _) = _
    ring
  have hbig : branchPath b' ∈ Big T ε ↔ branchPath b ∈ Big T ε := by
    unfold Big
    simp only [mem_ofPred_eq, hper, hb, h.alive]
  refine ⟨hbig, ?_, congrArg P hs⟩
  unfold Sel Jumps
  simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, hs]
  refine and_congr hbig (and_congr_right fun _ => and_congr_right fun _ => ?_)
  exact forall_congr' fun i => and_congr_left fun hi => h.shift.isJump hb h.alive hi

/-- **The marked law up to a fixed time**, with the total length bounded below. -/
theorem horizon [IsFiniteMeasure μ] {Y : ℕ → Ω → CriticalBranch} {q : ℕ → ℝ}
    (hX : AEMeasurable X μ) (hY : ∀ k, AEMeasurable (Y k) μ) (hF : ∀ k, FullMarkedLaw μ (Y k))
    (hnear : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, (T : ℝ≥0∞) < (branchPath (X ω)).1 →
      ∀ᶠ k in atTop, Near (q k) T (X ω) (Y k ω))
    {T : ℝ≥0} {ε : ℝ} (hm : Tendsto (fun k => μ {ω | branchPath (Y k ω) ∈ Big T ε}) atTop
      (𝓝 (μ {ω | branchPath (X ω) ∈ Big T ε})))
    {f : Fin n → S05.D → ℝ≥0∞} (hf : ∀ i, Measurable (f i))
    (hfi : ∀ i, S05.RootInvariant 2 (f i)) (hf1 : ∀ i d, f i d ≤ 1)
    {P : RawPath → Fin n → Mark} (hP : Measurable P) {A : Set RawPath} (hA : MeasurableSet A) :
    ∫⁻ ω in (fun ω => branchPath (X ω)) ⁻¹' Sel T ε P A,
        pay X (fun v => P (stopPath T v.2)) f ω ∂μ =
      ∫⁻ ω in (fun ω => branchPath (X ω)) ⁻¹' Sel T ε P A,
        ker X (fun v => P (stopPath T v.2)) f ω ∂μ := by
  let Pk : ℕ → RawPath → Fin n → Mark := fun k w => P (shiftPath (-(q k, -q k)) w)
  let Ak : ℕ → Set RawPath := fun k => shiftPath (-(q k, -q k)) ⁻¹' A
  have hPk : ∀ k, Measurable (Pk k) := fun k => hP.comp (measurable_shiftPath _)
  have hAk : ∀ k, MeasurableSet (Ak k) := fun k => measurable_shiftPath _ hA
  have hst : ∀ {Q : RawPath → Fin n → Mark}, Measurable Q →
      Measurable fun v : CornerPath => Q (stopPath T v.2) := fun hQ =>
    hQ.comp ((measurable_stopPath T).comp measurable_snd)
  have hSX : NullMeasurableSet ((fun ω => branchPath (X ω)) ⁻¹' Sel T ε P A) μ :=
    (aem_path hX).nullMeasurable (measurable_Sel T ε hP hA)
  have hSY : ∀ k, NullMeasurableSet
      ((fun ω => branchPath (Y k ω)) ⁻¹' Sel T ε (Pk k) (Ak k)) μ := fun k =>
    (aem_path (hY k)).nullMeasurable (measurable_Sel T ε (hPk k) (hAk k))
  -- the limit for a bounded functional which near branches read in the same way
  have lim : ∀ (R : (Ω → CriticalBranch) → (CornerPath → Fin n → Mark) → Ω → ℝ≥0∞),
      (∀ k, AEMeasurable (R (Y k) fun v => Pk k (stopPath T v.2)) μ) →
      (∀ Z p ω, R Z p ω ≤ 1) →
      (∀ ω k, (T : ℝ≥0∞) < (branchPath (X ω)).1 → Near (q k) T (X ω) (Y k ω) →
        branchPath (X ω) ∈ Sel T ε P A →
        R (Y k) (fun v => Pk k (stopPath T v.2)) ω = R X (fun v => P (stopPath T v.2)) ω) →
      Tendsto (fun k => ∫⁻ ω in (fun ω => branchPath (Y k ω)) ⁻¹' Sel T ε (Pk k) (Ak k),
          R (Y k) (fun v => Pk k (stopPath T v.2)) ω ∂μ) atTop
        (𝓝 (∫⁻ ω in (fun ω => branchPath (X ω)) ⁻¹' Sel T ε P A,
          R X (fun v => P (stopPath T v.2)) ω ∂μ)) := by
    intro R hR hR1 hRe
    simp_rw [← lintegral_indicator₀ hSX, ← fun k => lintegral_indicator₀ (hSY k)]
    refine lintegral_tendsto_of_eventually
      (G := fun k => {ω | branchPath (Y k ω) ∈ Big T ε})
      (G₀ := {ω | branchPath (X ω) ∈ Big T ε})
      (E := {ω | (T : ℝ≥0∞) < (branchPath (X ω)).1})
      (fun k => (hR k).indicator₀ (hSY k))
      (nullMeasurableSet_lt aemeasurable_const (aem_path hX).fst)
      (fun k => (aem_path (hY k)).nullMeasurable (measurable_Big T ε))
      (fun k ω => ?_) (fun ω hω => ?_) (fun ω hω => hω.1) ?_ hm
    · by_cases h : ω ∈ (fun ω => branchPath (Y k ω)) ⁻¹' Sel T ε (Pk k) (Ak k)
      · rw [indicator_of_mem h, indicator_of_mem (show ω ∈ {ω | branchPath (Y k ω) ∈ Big T ε}
          from h.1)]
        exact hR1 _ _ _
      · rw [indicator_of_notMem h]; exact zero_le
    · exact indicator_of_notMem (fun h => hω h.1.1) _
    · filter_upwards [hnear] with ω hω hT
      filter_upwards [hω T hT] with k hk
      obtain ⟨h1, h2, h3⟩ := hk.read hT ε P A
      refine ⟨?_, h1⟩
      by_cases h : branchPath (X ω) ∈ Sel T ε P A
      · rw [indicator_of_mem (show ω ∈ (fun ω => branchPath (X ω)) ⁻¹' Sel T ε P A from h),
          indicator_of_mem (show ω ∈ (fun ω => branchPath (Y k ω)) ⁻¹' Sel T ε (Pk k) (Ak k)
            from h2.2 h)]
        exact hRe ω k hT hk h
      · rw [indicator_of_notMem (show ω ∉ (fun ω => branchPath (X ω)) ⁻¹' Sel T ε P A from h),
          indicator_of_notMem (show ω ∉ (fun ω => branchPath (Y k ω)) ⁻¹' Sel T ε (Pk k) (Ak k)
            from fun h' => h (h2.1 h'))]
  have l1 := lim (fun Z p => pay Z p f) (fun k => aem_pay (hY k) (hst (hPk k)) hf)
    (fun Z p ω => pay_le hf1 ω) (fun ω k hT hk h => by
      unfold pay
      refine Finset.prod_congr rfl fun i _ => ?_
      have e : Pk k (stopPath T (branchPath (Y k ω)).2) = P (stopPath T (branchPath (X ω)).2) :=
        (hk.read hT ε P A).2.2
      dsimp only
      rw [e]
      exact hk.payload _ (h.2.2.2 i).2 (h.2.2.2 i).1 _)
  have l2 := lim (fun Z p => ker Z p f) (fun k => aem_ker (hY k) (hst (hPk k)) hf)
    (fun Z p ω => ker_le hf1 ω) (fun ω k hT hk h => by
      unfold ker branchJumpKernel
      refine Finset.prod_congr rfl fun i _ => ?_
      have e : Pk k (stopPath T (branchPath (Y k ω)).2) = P (stopPath T (branchPath (X ω)).2) :=
        (hk.read hT ε P A).2.2
      dsimp only
      rw [e, hk.shift.jump (h.2.2.2 i).1.1 (h.2.2.2 i).2])
  refine tendsto_nhds_unique l1 (l2.congr fun k => ?_)
  exact (full_on (hY k) (hF k) (hst (hPk k)) hf hfi hf1 (measurable_Sel T ε (hPk k) (hAk k))
    fun v hv => ⟨hv.2.2.1, fun i => (hv.2.2.2 i).1⟩).symm

#print axioms horizon
end CriticalFK.P756
