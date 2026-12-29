import CriticalFK.P1271Step
import CriticalFK.P908Good
import CriticalFK.P653Plan

/-! P1271: the disk at a node of a fan is independent of all paths above it and of all numbers (`P653.Gap3`). -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1271
open S48 S07 P660 P908

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- Paths above the depth `d` of the ray, and all numbers. -/
def known (Φ : FanSpace T Z) (a : List ℕ) (ω0 : Ω) (d : ℕ) (z : Z) : Vec × Marks := (above Φ a ω0 d z, Φ.marks z)

theorem measurable_known {Φ : FanSpace T Z} (h : IsFan Φ) (a : List ℕ) (ω0 : Ω) (d : ℕ) : Measurable (known Φ a ω0 d) :=
  (measurable_above h a ω0 d).prodMk h.2.2.2.2.2.1

theorem above_take (Φ : FanSpace T Z) (a : List ℕ) (ω0 : Ω) (d : ℕ) : above Φ a ω0 d = above Φ (a.take d) ω0 d := by
  funext z i
  by_cases hi : i < d
  · simp [above, past, hi, List.take_take, min_eq_left hi.le]
  · simp [above, past, hi]

theorem rim_known {Φ : FanSpace T Z} {z : Z} (hp : ∀ a, Plain (Φ.path z a)) (a : List ℕ) (ω0 : Ω) {d : ℕ} (hd : d ≤ a.length) :
    rayRim (toCoord (startRim Φ.start)) (a.take d) (above Φ a ω0 d z) = toCoord (Φ.rim z (a.take d)) := by
  have hl : (a.take d).length = d := by rw [List.length_take]; omega
  have := rayRim_eq hp (a.take d) ω0
  rw [hl] at this
  rw [above_take]; exact this

/-- The target as a function of the paths above and the numbers. -/
def aimAt (c0 : Coord) (b : List ℕ) (x : Vec × Marks) : ℝ :=
  (x.2 (rayRim c0 b x.1).1 (idxM (rayRim c0 b x.1) x.2 + 1) - (rayRim c0 b x.1).2.2.2.1) * (rayRim c0 b x.1).2.2.2.2

theorem measurable_aimAt (c0 : Coord) (b : List ℕ) : Measurable (aimAt c0 b) := by
  have h1 : Measurable fun x : Vec × Marks => rayRim c0 b x.1 := (measurable_rayRim c0 b).comp measurable_fst
  have h3 : Measurable fun x : Vec × Marks => x.2 (rayRim c0 b x.1).1 (idxM (rayRim c0 b x.1) x.2 + 1) :=
    measurable_entry.comp ((measurable_snd.prodMk h1.fst).prodMk
      ((measurable_of_countable Nat.succ).comp (measurable_idxM.comp (h1.prodMk measurable_snd))))
  exact (h3.sub h1.snd.snd.snd.fst).mul h1.snd.snd.snd.snd

theorem aim_known {Φ : FanSpace T Z} {z : Z} (hp : ∀ a, Plain (Φ.path z a)) (ha : Aims Φ z) (a : List ℕ) (ω0 : Ω) {d : ℕ}
    (hd : d ≤ a.length) : tgt (T.path (Φ.node z (a.take d))) = aimAt (toCoord (startRim Φ.start)) (a.take d) (known Φ a ω0 d z) := by
  unfold aimAt known
  dsimp only
  rw [rim_known hp a ω0 hd, idxM_eq]
  exact (aim ha a d).2

/-- The statement at depth `d`. -/
def Free (Φ : FanSpace T Z) (a : List ℕ) (ω0 : Ω) (d : ℕ) : Prop :=
  Φ.law.map (fun z => (known Φ a ω0 d z, T.disk (Φ.node z (a.take d)))) = (Φ.law.map (known Φ a ω0 d)).prod unitLaw

theorem free_zero {Φ : FanSpace T Z} (h : IsFan Φ) (a : List ℕ) (ω0 : Ω) : Free Φ a ω0 0 := by
  have hT := h.1
  have := unit_prob hT
  have := h.2.2.2.1
  have hm : Measurable fun z => (T.disk (Φ.node z []), Φ.marks z) := (hT.2.1.comp (h.2.2.2.2.1 [])).prodMk h.2.2.2.2.2.1
  have h1 : Φ.law.map (fun z => (T.disk (Φ.node z []), Φ.marks z)) = unitLaw.prod marksLaw := h.2.2.2.2.2.2.1
  let c : Marks → Vec × Marks := fun m => ((fun _ => T.path ω0 : Vec), m)
  have hc : Measurable c := measurable_const.prodMk measurable_id
  have hk : known Φ a ω0 0 = c ∘ Φ.marks := by
    funext z; refine Prod.ext ?_ rfl
    funext i; simp [known, c, above, past]
  have h2 : Φ.law.map Φ.marks = marksLaw := by
    have := congrArg Measure.snd h1
    rw [Measure.snd_prod, Measure.snd, Measure.map_map measurable_snd hm] at this
    exact this
  have h3 : Φ.law.map (known Φ a ω0 0) = marksLaw.map c := by
    rw [hk, ← Measure.map_map hc h.2.2.2.2.2.1, h2]
  have m4 : Measurable fun q : LoopDisk × Marks => (c q.2, q.1) := (hc.comp measurable_snd).prodMk measurable_fst
  have h4 : (fun z => (known Φ a ω0 0 z, T.disk (Φ.node z (a.take 0)))) =
      (fun q : LoopDisk × Marks => (c q.2, q.1)) ∘ fun z => (T.disk (Φ.node z []), Φ.marks z) := by
    funext z; rw [hk]; rfl
  unfold Free
  rw [h3, h4, ← Measure.map_map m4 hm, h1, ← Measure.prod_swap, Measure.map_map m4 measurable_swap]
  have h5 := Measure.map_prod_map marksLaw unitLaw hc measurable_id
  rw [Measure.map_id] at h5
  rw [h5]; rfl

theorem free_succ {Φ : FanSpace T Z} (h : IsFan Φ) (a : List ℕ) (ω0 : Ω) {d : ℕ} (hd : d + 1 ≤ a.length) (ih : Free Φ a ω0 d) :
    Free Φ a ω0 (d + 1) := by
  have hf := h
  have hT := h.1
  have := hT.1
  have := unit_prob hT
  obtain ⟨-, htf, -, hp, h2, h3, -, hgive, haim, κ, hκ, hlaw⟩ := h
  have hdl : d < a.length := by omega
  have hx := measurable_known hf a ω0 d
  have hx' := measurable_known hf a ω0 (d + 1)
  set c0 := toCoord (startRim Φ.start)
  set i := a.getD d 0
  set b := a.take (d + 1) with hb
  have hbs : b = a.take d ++ [i] := take_step hdl
  -- the piece as a function of what is known, turned at a fresh birth
  let g : (Vec × Marks) × LoopDisk → LoopDisk := fun q => if (rayRim c0 b q.1.1).1 = b then turn (q.1.2 b 0) q.2 else q.2
  have hg : Measurable g := by
    have m1 : Measurable fun q : (Vec × Marks) × LoopDisk => (rayRim c0 b q.1.1).1 := ((measurable_rayRim c0 b).comp measurable_fst.fst).fst
    have m2 : Measurable fun q : (Vec × Marks) × LoopDisk => q.1.2 b 0 :=
      (measurable_pi_apply 0).comp ((measurable_pi_apply b).comp measurable_fst.snd)
    exact Measurable.ite (m1 (measurableSet_singleton b)) (measurable_turn2.comp (m2.prodMk measurable_snd)) measurable_snd
  have hgu : ∀ x, ∀ f : LoopDisk → ℝ≥0∞, Measurable f → ∫⁻ y, f (g (x, y)) ∂unitLaw = ∫⁻ y, f y ∂unitLaw := by
    intro x f hf
    by_cases hc : (rayRim c0 b x.1).1 = b
    · simp only [g, hc, ite_true]
      rw [← lintegral_map hf (P651.measurable_turn _), P651.turn_law]
    · simp only [g, hc, ite_false]
  have hpl : ∀ᵐ z ∂Φ.law, ∀ a, Plain (Φ.path z a) := paths_ae hf
  let up : (Vec × Marks) × CornerPath → Vec × Marks := fun q => (Function.update q.1.1 d q.2, q.1.2)
  have hup : Measurable up := ((measurable_update (X := CornerPath) d).comp (measurable_fst.fst.prodMk measurable_snd)).prodMk measurable_fst.snd
  have hk : ∀ z, known Φ a ω0 (d + 1) z = up (known Φ a ω0 d z, T.path (Φ.node z (a.take d))) := fun z => by
    simp only [known, up, above_succ]
  have hdisk : ∀ᵐ z ∂Φ.law, T.disk (Φ.node z b) =
      g (known Φ a ω0 (d + 1) z, T.disk (T.shift (rankM (T.path (Φ.node z (a.take d))) i) (Φ.node z (a.take d)))) := by
    filter_upwards [hpl, hgive] with z h4 h5
    have h6 := h5 (a.take d) i
    rw [← hbs] at h6
    rw [h6]
    unfold FanSpace.given
    rw [← hbs]
    have hr : rayRim c0 b (above Φ a ω0 (d + 1) z) = toCoord (Φ.rim z b) := rim_known h4 a ω0 hd
    have hne : b ≠ [] := by rw [hbs]; simp
    have hfr : Φ.Fresh z b ↔ (rayRim c0 b (above Φ a ω0 (d + 1) z)).1 = b := by
      rw [hr]; simp [FanSpace.Fresh, toCoord, hne]
    have hrk : bySize (Φ.path z (a.take d)) i = rankM (T.path (Φ.node z (a.take d))) i := bySize_eq (h4 _).2 i
    rw [hrk]
    by_cases hc : Φ.Fresh z b
    · simp only [g, known, hc, hfr.1 hc, ite_true]
    · have hc' := fun h => hc (hfr.2 h)
      rw [ite_eq_right hc]
      exact (ite_eq_right hc').symm
  have hstep : ∀ n, ∀ F : (Vec × Marks) × (CornerPath × LoopDisk) → ℝ≥0∞, Measurable F →
      ∫⁻ z, F (known Φ a ω0 d z, (T.path (Φ.node z (a.take d)), T.disk (T.shift n (Φ.node z (a.take d))))) ∂Φ.law =
        ∫⁻ z, ∫⁻ y, F (known Φ a ω0 d z, (T.path (Φ.node z (a.take d)), y)) ∂unitLaw ∂Φ.law := by
    intro n F hF
    refine node_step hT htf hκ hx (h2 _) (fun A B hA hB => ?_) ih (measurable_aimAt c0 (a.take d)) ?_ (node_law hf _) n hF
    · exact ray_law hf a ω0 hlaw (by omega) (A := (fun x : Past Ω => ((fun i => T.path (x.1 i) : Vec), x.2.2)) ⁻¹' A)
        ((((measurable_paths hT).comp measurable_fst).prodMk measurable_snd.snd) hA) hB
    · filter_upwards [hpl, haim] with z h4 h5 using aim_known h4 h5 a ω0 (by omega)
  unfold Free
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have mk : Measurable fun q : (Vec × Marks) × (CornerPath × LoopDisk) => (up (q.1, q.2.1), g (up (q.1, q.2.1), q.2.2)) := by
    have m1 : Measurable fun q : (Vec × Marks) × (CornerPath × LoopDisk) => up (q.1, q.2.1) :=
      hup.comp (measurable_fst.prodMk measurable_snd.fst)
    exact m1.prodMk (hg.comp (m1.prodMk measurable_snd.snd))
  let G : ℕ → (Vec × Marks) × (CornerPath × LoopDisk) → ℝ≥0∞ := fun n q =>
    {v : CornerPath | rankM v i = n}.indicator (fun _ => F (up (q.1, q.2.1), g (up (q.1, q.2.1), q.2.2))) q.2.1
  have hG : ∀ n, Measurable (G n) := fun n =>
    Measurable.ite (measurable_snd.fst ((measurable_rankM i) (measurableSet_singleton n))) (hF.comp mk) measurable_const
  have hsum : ∀ (z : Z) (y : ℕ → LoopDisk), ∑' n, G n (known Φ a ω0 d z, (T.path (Φ.node z (a.take d)), y n)) =
      F (known Φ a ω0 (d + 1) z, g (known Φ a ω0 (d + 1) z, y (rankM (T.path (Φ.node z (a.take d))) i))) := by
    intro z y
    refine (tsum_eq_single (rankM (T.path (Φ.node z (a.take d))) i) fun n hn => ?_).trans ?_
    · exact indicator_of_notMem (s := {v : CornerPath | rankM v i = n}) (fun h => hn (Eq.symm h)) _
    rw [hk]
    exact indicator_of_mem (s := {v : CornerPath | rankM v i = rankM (T.path (Φ.node z (a.take d))) i}) rfl _
  have mp : Measurable fun z => T.path (Φ.node z (a.take d)) := hT.2.2.1.comp (h2 _)
  have m5 : Measurable fun z => (known Φ a ω0 (d + 1) z, T.disk (Φ.node z b)) := hx'.prodMk (hT.2.1.comp (h2 _))
  have m6 : Measurable fun x : Vec × Marks => ∫⁻ y, F (x, y) ∂unitLaw := hF.lintegral_prod_right'
  rw [lintegral_map hF m5, lintegral_prod _ hF.aemeasurable, lintegral_map m6 hx']
  calc ∫⁻ z, F (known Φ a ω0 (d + 1) z, T.disk (Φ.node z b)) ∂Φ.law
      = ∫⁻ z, ∑' n, G n (known Φ a ω0 d z, (T.path (Φ.node z (a.take d)), T.disk (T.shift n (Φ.node z (a.take d))))) ∂Φ.law := by
        refine lintegral_congr_ae (hdisk.mono fun z hz => ?_)
        have := hsum z fun n => T.disk (T.shift n (Φ.node z (a.take d)))
        simp only [hz]
        exact this.symm
    _ = ∑' n, ∫⁻ z, G n (known Φ a ω0 d z, (T.path (Φ.node z (a.take d)), T.disk (T.shift n (Φ.node z (a.take d))))) ∂Φ.law :=
        lintegral_tsum fun n => ((hG n).comp (hx.prodMk (mp.prodMk (hT.2.1.comp ((hT.2.2.2.1 n).comp (h2 _)))))).aemeasurable
    _ = ∑' n, ∫⁻ z, ∫⁻ y, G n (known Φ a ω0 d z, (T.path (Φ.node z (a.take d)), y)) ∂unitLaw ∂Φ.law :=
        tsum_congr fun n => hstep n (G n) (hG n)
    _ = ∫⁻ z, ∫⁻ y, ∑' n, G n (known Φ a ω0 d z, (T.path (Φ.node z (a.take d)), y)) ∂unitLaw ∂Φ.law := by
        have m7 : ∀ n, Measurable fun q : Z × LoopDisk => G n (known Φ a ω0 d q.1, (T.path (Φ.node q.1 (a.take d)), q.2)) := fun n =>
          (hG n).comp ((hx.comp measurable_fst).prodMk ((mp.comp measurable_fst).prodMk measurable_snd))
        rw [← lintegral_tsum fun n => (m7 n).lintegral_prod_right'.aemeasurable]
        exact lintegral_congr fun z => (lintegral_tsum fun n => ((m7 n).comp measurable_prodMk_left).aemeasurable).symm
    _ = ∫⁻ z, ∫⁻ y, F (known Φ a ω0 (d + 1) z, y) ∂unitLaw ∂Φ.law := by
        refine lintegral_congr fun z => ?_
        rw [← hgu (known Φ a ω0 (d + 1) z) (fun y => F (known Φ a ω0 (d + 1) z, y)) (hF.comp measurable_prodMk_left)]
        exact lintegral_congr fun y => hsum z fun _ => y

theorem free_all {Φ : FanSpace T Z} (h : IsFan Φ) (a : List ℕ) (ω0 : Ω) : ∀ d ≤ a.length, Free Φ a ω0 d := by
  intro d
  induction d with
  | zero => exact fun _ => free_zero h a ω0
  | succ d ih => exact fun hd => free_succ h a ω0 hd (ih (by omega))

/-- **The disk at an address is independent of the paths above it and of all numbers.** -/
theorem Gap3_of : CriticalFK.P653.Gap3 := by
  intro Ω Z _ _ T Φ h a
  have hT := h.1
  have := hT.1
  have := unit_prob hT
  have := h.2.2.2.1
  obtain ⟨ω0⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure T.law
  have h1 := free_all h a ω0 a.length le_rfl
  unfold Free at h1
  rw [List.take_length] at h1
  let r : Vec × Marks → P653.History a × Marks := fun x => (fun b => x.1 b.1.length, x.2)
  have hr : Measurable r := (Measurable.of_eval fun b => (measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd
  have hk : (fun z => (P653.history Φ a z, Φ.marks z)) = r ∘ known Φ a ω0 a.length := by
    funext z
    refine Prod.ext (funext fun b => ?_) rfl
    have hl : b.1.length < a.length := b.2.1.length_le.lt_of_ne fun h => b.2.2 (b.2.1.eq_of_length h)
    simp only [Function.comp, r, known, above, past, hl, ite_true]
    rw [← List.prefix_iff_eq_take.1 b.2.1]
    rfl
  have hx := measurable_known h a ω0 a.length
  have hx2 : Measurable fun z => (known Φ a ω0 a.length z, T.disk (Φ.node z a)) := hx.prodMk (hT.2.1.comp (h.2.2.2.2.1 a))
  have e : (fun z => ((P653.history Φ a z, Φ.marks z), T.disk (Φ.node z a))) =
      Prod.map r id ∘ fun z => (known Φ a ω0 a.length z, T.disk (Φ.node z a)) := by
    funext z; exact Prod.ext (congrFun hk z) rfl
  have h5 := Measure.map_prod_map (Φ.law.map (known Φ a ω0 a.length)) unitLaw hr measurable_id
  rw [Measure.map_id] at h5
  rw [e, ← Measure.map_map (hr.prodMap measurable_id) hx2, h1, hk, ← Measure.map_map hr hx, h5]

end CriticalFK.P1271
#print axioms CriticalFK.P1271.Gap3_of
