import CriticalFK.P166Fresh
import CriticalFK.P166Consistent

/-! **Two targets**: the tree with the reference target and one more target. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P166
open S08 F14 P165

variable {k : ℕ}

lemma map_bind' {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (m : Measure X) {F : X → Measure Y} (hF : AEMeasurable F m) {g : Y → Z} (hg : Measurable g) :
    (m.bind F).map g = m.bind fun x => (F x).map g := by
  have hF' : AEMeasurable (fun x => (F x).map g) m :=
    (Measure.measurable_map _ hg).comp_aemeasurable hF
  ext A hA
  rw [Measure.map_apply hg hA, Measure.bind_apply (hg hA) hF, Measure.bind_apply hA hF']
  refine lintegral_congr fun x => ?_
  rw [Measure.map_apply hg hA]

lemma bind_congr' {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {m : Measure X}
    {F G : X → Measure Y} (h : ∀ᵐ x ∂m, F x = G x) : m.bind F = m.bind G := by
  unfold Measure.bind; congr 1; exact Measure.map_congr h

/-! ### Discrete side -/
section disc
variable (hp : ∀ b, IsProbabilityMeasure (peelingSequenceLaw b))
include hp

lemma discChild_prob (fuel : ℕ) (b : SideLengths) (r : Fin k → DiscreteRequest) (l : Fin k)
    (w : PeelingSequence) : IsProbabilityMeasure (discChild fuel b r l w) := by
  unfold discChild
  split_ifs
  · exact disc_prob hp fuel _ _
  · infer_instance

lemma measurable_discKernel (fuel : ℕ) (b : SideLengths) (r : Fin k → DiscreteRequest) :
    Measurable fun w => (Measure.pi fun l => discChild fuel b r l w).map fun c => discGlue b r (w, c) :=
  measurable_map_param (measurable_pi_param (fun l => measurable_discChild fuel b r l)
    fun w l => (discChild_prob hp fuel b r l w).measure_univ.le)
      (fun w => pi_mass fun l => (discChild_prob hp fuel b r l w).measure_univ.le)
        (measurable_discGlue b r)

/-- The route without redirection has the law of a route from the source. -/
theorem disc_top (fuel : ℕ) (b : SideLengths) {r : Fin k → DiscreteRequest} {i : Fin k}
    (hi : r i = none) : (targetTreeLaw (fuel + 1) b r).map (fun w => w i) = peelingSequenceLaw b := by
  have he : Measurable fun w : Fin k → PeelingSequence => w i := measurable_pi_apply i
  rw [disc_succ, map_bind' _ (measurable_discKernel hp fuel b r).aemeasurable he]
  have : ∀ w, ((Measure.pi fun l => discChild fuel b r l w).map fun c => discGlue b r (w, c)).map
      (fun w => w i) = Measure.dirac w := fun w => by
    have := fun l => discChild_prob hp fuel b r l w
    have hg : Measurable fun c => discGlue b r (w, c) :=
      (measurable_discGlue b r).comp measurable_prodMk_left
    rw [Measure.map_map he hg]
    have e : ((fun w : Fin k → PeelingSequence => w i) ∘ fun c => discGlue b r (w, c)) = fun _ => w := by
      funext c; simp only [Function.comp_apply, discGlue, hi]; rfl
    rw [e, Measure.map_const, measure_univ, one_smul]
  simp only [this]
  exact Measure.bind_dirac

def twoD (a : Side) (h : ℕ) : Fin 2 → DiscreteRequest := ![none, some ⟨a, h⟩]

theorem disc_two (b : SideLengths) (a : Side) (h : ℕ) :
    (finiteRouteLaw b (twoD a h)).map (fun w => (w 0, w 1)) = discreteTwoTargetLaw b a h := by
  have he : Measurable fun w : Fin 2 → PeelingSequence => (w 0, w 1) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  unfold finiteRouteLaw discreteTwoTargetLaw
  rw [disc_succ, map_bind' _ (measurable_discKernel hp 2 b _).aemeasurable he]
  congr 1
  funext w
  have hpr := fun l => discChild_prob hp 2 b (twoD a h) l w
  have hg : Measurable fun c => discGlue b (twoD a h) (w, c) :=
    (measurable_discGlue b _).comp measurable_prodMk_left
  have hred : Measurable fun x : PeelingSequence => (w, redirectSequence b w x a h) := by
    have h1 := (measurable_discGlue b (twoD a h)).comp (measurable_prodMk_left (x := w))
    have h2 : Measurable fun (x : PeelingSequence) (_ _ : Fin 2) => x :=
      Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_id
    have h3 := ((measurable_pi_apply 1).comp h1).comp h2
    exact measurable_const.prodMk h3
  set L := discreteLeader b w (twoD a h) 1 with hL
  have hev : Measurable fun c : Fin 2 → Fin 2 → PeelingSequence => c L := measurable_pi_apply L
  have hev1 : Measurable fun c : Fin 2 → PeelingSequence => c 1 := measurable_pi_apply 1
  rw [Measure.map_map he hg]
  change (Measure.pi fun l => discChild 2 b (twoD a h) l w).map
    ((fun x => (w, redirectSequence b w x a h)) ∘ ((fun c => c 1) ∘ fun c => c L)) = _
  rw [← Measure.map_map hred (hev1.comp hev), ← Measure.map_map hev1 hev,
    (measurePreserving_eval (fun l => discChild 2 b (twoD a h) l w) L).map_eq]
  congr 1
  cases hf : forkData b w a h with
  | none =>
    have hk : ∀ l, discreteForkKey b w (twoD a h l) = none := fun l => by
      fin_cases l
      · rfl
      · simp [twoD, discreteForkKey, hf]
    have : discChild 2 b (twoD a h) L w = Measure.dirac fun _ _ => none := by
      unfold discChild; rw [ite_eq_right]; rw [hk L]; simp
    rw [this]
    exact Measure.map_dirac' hev1 _
  | some f =>
    have h1 : discreteForkKey b w (twoD a h 1) = some (a, f.1) := by
      simp [twoD, discreteForkKey, hf]
    have h0 : discreteForkKey b w (twoD a h 0) = none := rfl
    have hL1 : L = 1 := by
      rw [hL]; unfold discreteLeader
      rw [h1]
      simp [List.finRange_succ, h0, h1]
    have hc : discreteLeader b w (twoD a h) L = L ∧ (discreteForkKey b w (twoD a h L)).isSome := by
      rw [hL1]; exact ⟨hL.symm.trans hL1, by rw [h1]; rfl⟩
    have : discChild 2 b (twoD a h) L w =
        targetTreeLaw 2 f.2.1 (childDiscreteRequests b w (twoD a h) 1) := by
      unfold discChild
      rw [ite_eq_left hc, hL1]
      congr 1
      simp [twoD, childDiscreteStart, hf]
    rw [this]
    exact disc_top hp 1 _ (childDisc_self b w _ 1)
end disc

/-! ### Real side -/
section real
variable (h : S07.L5_1)
include h

lemma realKernel_ae (fuel : ℕ) {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) {q : Fin k → RealRequest}
    (hq : ValidRequests z q) :
    ∀ᵐ v ∂S07.cornerLaw z, ∀ l, IsProbabilityMeasure (realChild fuel q l v) := by
  filter_upwards [good_ae h hz hq] with v hv l
  unfold realChild
  split_ifs with hl
  · have := child_valid hv.strict (isSome_ne hl.2)
    exact real_prob h fuel this.1 this.2
  · infer_instance

lemma measurable_realKernel (fuel : ℕ) (q : Fin k → RealRequest) :
    Measurable fun v => (Measure.pi fun l => realChild fuel q l v).map fun c => realGlue q (v, c) := by
  have h1 : ∀ v l, realChild fuel q l v univ ≤ 1 := fun v l => by
    unfold realChild
    split_ifs
    · exact (tree_measurable (measurable_cornerLaw h) (cornerLaw_mass h) fuel).2 _ _
    · simp
  exact measurable_map_param (measurable_pi_param (fun l => measurable_realChild h fuel q l) h1)
    (fun v => pi_mass (h1 v)) (measurable_realGlue q)

theorem real_top (fuel : ℕ) {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) {q : Fin k → RealRequest}
    (hq : ValidRequests z q) {i : Fin k} (hi : q i = none) :
    (realTargetTreeLaw (fuel + 1) z q).map (fun w => w i) = S07.cornerLaw z := by
  have he : Measurable fun w : Fin k → S07.CornerPath => w i := measurable_pi_apply i
  rw [real_succ, map_bind' _ (measurable_realKernel h fuel q).aemeasurable he]
  refine (bind_congr' (G := Measure.dirac) ?_).trans Measure.bind_dirac
  filter_upwards [realKernel_ae h fuel hz hq] with v hv
  have hg : Measurable fun c => realGlue q (v, c) := (measurable_realGlue q).comp measurable_prodMk_left
  rw [Measure.map_map he hg]
  have e : ((fun w : Fin k → S07.CornerPath => w i) ∘ fun c => realGlue q (v, c)) = fun _ => v := by
    funext c; simp only [Function.comp_apply, realGlue, hi]; rfl
  rw [e, Measure.map_const, measure_univ, one_smul]

def twoR (a : Side) (u : ℝ) : Fin 2 → RealRequest := ![none, some (a, u)]

omit h in
lemma twoR_valid {z : ℝ × ℝ} {a : Side} {u : ℝ} (h0 : 0 < u)
    (h1 : u < S07.coordinate (continuumSide a) z) : ValidRequests z (twoR a u) := by
  intro i a' u' hi
  fin_cases i
  · simp [twoR] at hi
  · simp only [twoR, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, Option.some.injEq,
      Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi; exact ⟨h0, h1⟩

theorem real_two {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) {a : Side} {u : ℝ} (h0 : 0 < u)
    (h1 : u < S07.coordinate (continuumSide a) z) :
    (realTargetTreeLaw 3 z (twoR a u)).map (fun w => (w 0, w 1)) = continuumTwoTargetLaw z a u := by
  have hq := twoR_valid h0 h1
  have he : Measurable fun w : Fin 2 → S07.CornerPath => (w 0, w 1) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  unfold continuumTwoTargetLaw
  rw [real_succ, map_bind' _ (measurable_realKernel h 2 _).aemeasurable he]
  refine bind_congr' ?_
  filter_upwards [realKernel_ae h 2 hz hq, good_ae h hz hq] with v hpr hv
  have hS : StrictSwallow v (continuumSide a) u := hv.strict 1 a u rfl
  have hg : Measurable fun c => realGlue (twoR a u) (v, c) :=
    (measurable_realGlue _).comp measurable_prodMk_left
  have hred : Measurable fun x : S07.CornerPath => (v, redirectCorner v x a u) := by
    have h1 := (measurable_realGlue (twoR a u)).comp (measurable_prodMk_left (x := v))
    have h2 : Measurable fun (x : S07.CornerPath) (_ _ : Fin 2) => x :=
      Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_id
    have h3 := ((measurable_pi_apply 1).comp h1).comp h2
    exact measurable_const.prodMk h3
  have k1 : realForkKey v (twoR a u 1) = some (a, swallowingTime v (continuumSide a) u) := key_real hS
  have k0 : realForkKey v (twoR a u 0) = none := rfl
  have hL1 : realLeader v (twoR a u) 1 = 1 := by
    unfold realLeader
    rw [k1]
    simp [List.finRange_succ, k0, k1]
  have hev : Measurable fun c : Fin 2 → Fin 2 → S07.CornerPath => c 1 := measurable_pi_apply 1
  have hev1 : Measurable fun c : Fin 2 → S07.CornerPath => c 1 := measurable_pi_apply 1
  rw [Measure.map_map he hg]
  have e : ((fun w : Fin 2 → S07.CornerPath => (w 0, w 1)) ∘ fun c => realGlue (twoR a u) (v, c)) =
      (fun x => (v, redirectCorner v x a u)) ∘ ((fun c => c 1) ∘ fun c => c 1) := by
    funext c
    simp only [Function.comp_apply, realGlue, hL1]
    rfl
  rw [e, ← Measure.map_map hred (hev1.comp hev), ← Measure.map_map hev1 hev,
    (measurePreserving_eval (fun l => realChild 2 (twoR a u) l v) 1).map_eq]
  congr 1
  have hval := child_valid hv.strict (l := (1 : Fin 2)) (by simp [twoR])
  have : realChild 2 (twoR a u) 1 v =
      realTargetTreeLaw 2 (forkSplit v a u) (childRealRequests v (twoR a u) 1) := by
    unfold realChild
    rw [ite_eq_left ⟨hL1, by rw [k1]; rfl⟩]; rfl
  rw [this]
  exact real_top h 1 hval.1 hval.2 (childReal_self v _ 1)
end real

end CriticalFK.P166
