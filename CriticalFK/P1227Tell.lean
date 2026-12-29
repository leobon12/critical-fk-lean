import CriticalFK.P1227Order

/-! P1227: the record of the root (path, source number, board) is independent of the worlds of its children, and these are independent worlds. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1227
open S48 P908 P909 P652

variable {Ω : Type} [MeasurableSpace Ω] (T : TreeSpace Ω) (f : (LoopDisk × ℝ) → unitInterval → Ω) (w : Option (ℝ × ℝ))

theorem measurable_kid (i : ℕ) : Measurable fun v => kid w v i := by
  unfold P909.kid
  exact P564.measurable_varying (f := fun (v : S07.CornerPath) n => childM [i] n (toCoord (startRim w)) v)
    (fun n => (measurable_childM [i] n).comp (measurable_const.prodMk measurable_id)) (measurable_rankM i)

/-- Record of the root and worlds of the children, from path, pieces, source number, list and the noise of the children. -/
def tell (q : ((S07.CornerPath × (ℕ → Ω)) × (ℝ × (ℕ → ℝ))) × Rest) : LimitRich × (ℕ → World) :=
  ((q.1.1.1, q.1.2.1, reveal (kid w q.1.1.1) q.1.2.2),
    fun i => childWorld T (kid w q.1.1.1 i) q.1.2.2 (q.1.1.2 (rankM q.1.1.1 i)) (q.2.1.1 i) (q.2.2 i) (q.2.1.2 i))

theorem measurable_g2 : Measurable fun q : Coord × P660.Marks × (ℕ → ℝ) => g2 q.1 q.2 :=
  Measurable.ite (measurable_fst.fst (measurableSet_singleton [])) (measurable_row.comp measurable_snd) measurable_snd.fst

variable {T} in
theorem measurable_tell (hT : IsDiskTree T) : Measurable (tell T w) := by
  have hv : Measurable fun q : ((S07.CornerPath × (ℕ → Ω)) × (ℝ × (ℕ → ℝ))) × Rest => q.1.1.1 := by fun_prop
  have hx : Measurable fun q : ((S07.CornerPath × (ℕ → Ω)) × (ℝ × (ℕ → ℝ))) × Rest => q.1.2.2 := by fun_prop
  have hk : Measurable fun q : ((S07.CornerPath × (ℕ → Ω)) × (ℝ × (ℕ → ℝ))) × Rest => kid w q.1.1.1 :=
    Measurable.of_eval fun i => (measurable_kid w i).comp hv
  refine (hv.prodMk (Measurable.prodMk (by fun_prop) (measurable_reveal.comp (hk.prodMk hx)))).prodMk (Measurable.of_eval fun i => ?_)
  have hki := (measurable_kid w i).comp hv
  have hω : Measurable fun q : ((S07.CornerPath × (ℕ → Ω)) × (ℝ × (ℕ → ℝ))) × Rest => q.1.1.2 (rankM q.1.1.1 i) :=
    P564.measurable_varying (f := fun (q : ((S07.CornerPath × (ℕ → Ω)) × (ℝ × (ℕ → ℝ))) × Rest) n => q.1.1.2 n) (fun n => by fun_prop)
      ((measurable_rankM i).comp hv)
  have hkeep := measurable_keep.comp (hki.prodMk (hx.prodMk (show Measurable fun q : ((S07.CornerPath × (ℕ → Ω)) × (ℝ × (ℕ → ℝ))) × Rest => q.2.2 i by fun_prop)))
  have h2 := measurable_g2.comp (hki.prodMk ((show Measurable fun q : ((S07.CornerPath × (ℕ → Ω)) × (ℝ × (ℕ → ℝ))) × Rest => q.2.1.1 i by fun_prop).prodMk hkeep))
  exact ((measurable_g3 T hT).comp (hki.prodMk (hω.prodMk h2))).prodMk (by fun_prop)

/-- With the target of the path put at the first entry in the start window. -/
def tell' (q : ((S07.CornerPath × (ℕ → Ω)) × (ℝ × (ℕ → ℝ))) × Rest) : LimitRich × (ℕ → World) :=
  tell T w ((q.1.1, (q.1.2.1, hat (startRim w).lo (startRim w).hi (S07.sidePath q.1.1.1 .left 0) q.1.2.2)), q.2)

variable {T} in
theorem measurable_tell' (hT : IsDiskTree T) : Measurable (tell' T w) := by
  refine (measurable_tell w hT).comp ?_
  have hu : Measurable fun q : ((S07.CornerPath × (ℕ → Ω)) × (ℝ × (ℕ → ℝ))) × Rest => S07.sidePath q.1.1.1 .left 0 :=
    (P142.measurable_side .left 0).comp (by fun_prop)
  exact (Measurable.prodMk (by fun_prop) (Measurable.prodMk (by fun_prop) ((measurable_hat _ _).comp (Measurable.prodMk (by fun_prop) hu)))).prodMk measurable_snd

/-! The numbers of the kept entries are drawn again. -/

/-- Noise with extra numbers for the kept entries, sorted as in `tell`. -/
def spread (q : (S07.CornerPath × (ℝ × (ℕ → ℝ))) × Fib Ω) : ((S07.CornerPath × (ℕ → Ω)) × (ℝ × (ℕ → ℝ))) × Rest :=
  (((q.1.1, q.2.1.1), (q.1.2.1, swapList (kid w q.1.1) q.1.2.2 fun n => q.2.1.2.2.1 (.inl n))), ((q.2.1.2.1, q.2.2), q.2.1.2.2.2))

/-- The record of the root. -/
def record (a : S07.CornerPath × (ℝ × (ℕ → ℝ))) : LimitRich :=
  (a.1, a.2.1, reveal (kid w a.1) (hat (startRim w).lo (startRim w).hi (S07.sidePath a.1 .left 0) a.2.2))

theorem measurable_record : Measurable (record w) := by
  have hu : Measurable fun q : S07.CornerPath × (ℝ × (ℕ → ℝ)) => S07.sidePath q.1 .left 0 := (P142.measurable_side .left 0).comp measurable_fst
  have mk : Measurable fun q : S07.CornerPath × (ℝ × (ℕ → ℝ)) => kid w q.1 := (Measurable.of_eval (measurable_kid w)).comp measurable_fst
  exact measurable_fst.prodMk (Measurable.prodMk (by fun_prop) (measurable_reveal.comp (mk.prodMk ((measurable_hat _ _).comp (Measurable.prodMk (by fun_prop) hu)))))

theorem inside_all {ι : Type} [Countable ι] : ∀ᵐ x ∂many ι I01.seedLaw, ∀ n, x n ∈ Ioo (0 : ℝ) 1 := by
  refine ae_all_iff.2 fun n => ?_
  have h1 := (measurePreserving_eval_infinitePi (fun _ : ℕ => I01.seedLaw) 0)
  have h2 : ∀ᵐ t ∂I01.seedLaw, t ∈ Ioo (0 : ℝ) 1 := by
    rw [← h1.map_eq]
    exact (ae_map_iff h1.measurable.aemeasurable measurableSet_Ioo).2 (inside_ae.mono fun x hx => hx 0)
  exact (measurePreserving_eval_infinitePi (fun _ : ι => I01.seedLaw) n).quasiMeasurePreserving.ae h2

variable {T} in
/-- For a good root: record and worlds after the kept entries are drawn again. -/
theorem tell_spread {a : S07.CornerPath × (ℝ × (ℕ → ℝ))} (hb : Board (kid w a.1) (startRim w).lo (startRim w).hi (S07.sidePath a.1 .left 0))
    (hx : Dense' a.2.2) {φ : Fib Ω} (hs : ∀ n, φ.1.2.2.1 n ∈ Ioo (0 : ℝ) 1) :
    tell' T w (spread w (a, φ)) = (record w a, fun i => ((g3 T (kid w a.1 i) (φ.1.1 (rankM a.1 i), g2 (kid w a.1 i) (φ.1.2.1 i, g1 (kid w a.1 i)
      (fun n => φ.1.2.2.1 ((fun p : ℕ × ℕ => (if (kid w a.1 p.1).1 = [] then .inl (slot (fun j => hat (startRim w).lo (startRim w).hi (S07.sidePath a.1 .left 0) a.2.2 j ∈
        Ioo (kid w a.1 p.1).2.1 (kid w a.1 p.1).2.2.1) p.2) else .inr p : ℕ ⊕ (ℕ × ℕ))) (i, n)), φ.1.2.2.2 i))), φ.2 i) : World)) := by
  have ht : ∀ n, (fun n => φ.1.2.2.1 (.inl n)) n ∈ Ioo (0 : ℝ) 1 := fun n => hs _
  refine Prod.ext (Prod.ext rfl (Prod.ext rfl (reveal_swap hb ht))) (funext fun i => ?_)
  change ((g3 T (kid w a.1 i) (φ.1.1 (rankM a.1 i), g2 (kid w a.1 i) (φ.1.2.1 i, keep (kid w a.1 i) (hat (startRim w).lo (startRim w).hi
    (S07.sidePath a.1 .left 0) (swapList (kid w a.1) a.2.2 fun n => φ.1.2.2.1 (.inl n))) (φ.1.2.2.2 i))), φ.2 i) : World) = _
  by_cases hi : (kid w a.1 i).1 = []
  · rw [keep_swap hb hx ht hi]
    unfold g1
    simp only [hi, ite_true]
  · unfold g2
    simp only [hi, ite_false]

end CriticalFK.P1227
