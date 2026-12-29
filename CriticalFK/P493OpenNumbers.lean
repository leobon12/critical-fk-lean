import CriticalFK.P493Perimeter
import CriticalFK.P493SelectionBounds

/-! The open perimeter is determined asymptotically by its selected jump. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P493
open S48
variable {Ω : Type} [MeasurableSpace Ω]

theorem open_perimeter_ratio_at {O : OpenStep Ω} {T : TreeSpace Ω}
    {d : ℕ} {pick : S07.CornerPath → Option ℕ} {k : ℕ → ℕ}
    {z : O.Out × Ω}
    (hz : ∀ C : ℕ → FDisk, (∀ n, (C n).1.1 = O.per n z.1) →
      ∃ L : LevelData, (∀ n, L.x n = O.fill n z.1 (C n)) ∧
        Level T (O.tree z.1 z.2) L ∧ LateSmall T (O.tree z.1 z.2) L ∧
        ∀ j, (T.piece (O.tree z.1 z.2) j).isSome →
          if pick (T.path (O.tree z.1 z.2)) = some j then
            T.shift j (O.tree z.1 z.2) = z.2 ∧ ∀ᶠ n in atTop, L.child j n = C n
          else ∀ ε > 0, ∀ᶠ n in atTop,
            Near T d ε (L.child j n) (T.shift j (O.tree z.1 z.2)))
    (hk : ∀ n C, C.1.1 = O.per n z.1 → (O.fill n z.1 C).1.1 = k n)
    {j : ℕ} (hj : pick (T.path (O.tree z.1 z.2)) = some j)
    (hp : (S07.jumpEnumeration (T.path (O.tree z.1 z.2)) j).isSome) :
    Tendsto (fun n => (O.per n z.1 : ℝ) / k n) atTop
      (𝓝 (selectedSize (T.path (O.tree z.1 z.2)) (pick (T.path (O.tree z.1 z.2))))) := by
  choose C hC using fun n => exists_finite_filling (O.per n z.1)
  obtain ⟨L, hx, hL, -, hchild⟩ := hz C hC
  have hsome := hL.2.2.2.1.2.2.2.2.2.2.2.2.1 j hp
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hsome
  have hchild' := hchild j hsome
  rw [if_pos hj] at hchild'
  have hsize (n : ℕ) : L.size n = k n := by
    change (L.x n).1.1 = k n
    rw [hx n]
    exact hk n (C n) (hC n)
  have hrat := level_child_ratio hL hc
  rw [piece_jumpSize hL.2.2.2.1 hc] at hrat
  rw [hj, selectedSize_some]
  apply hrat.congr'
  filter_upwards [hchild'.2] with n hn
  rw [hn, hC n, hsize n]

theorem positive_ratio_diverges {p k : ℕ → ℕ} {s : ℝ}
    (hk : Tendsto k atTop atTop)
    (hr : Tendsto (fun n => (p n : ℝ) / k n) atTop (𝓝 s)) (hs : 0 < s) :
    Tendsto p atTop atTop := by
  have hk' : Tendsto (fun n => (k n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hk
  have hp' : Tendsto (fun n => (p n : ℝ)) atTop atTop := by
    have hmul := hr.pos_mul_atTop hs hk'
    apply hmul.congr'
    filter_upwards [hk.eventually_gt_atTop 0] with n hn
    exact div_mul_cancel₀ _ (by exact_mod_cast hn.ne')
  exact tendsto_natCast_atTop_iff.mp hp'

#print axioms open_perimeter_ratio_at

theorem open_perimeter_ae {O : OpenStep Ω} {T : TreeSpace Ω} (hT : IsDiskTree T)
    {d : ℕ} {pick : S07.CornerPath → Option ℕ} {k : ℕ → ℕ}
    (hk : Tendsto k atTop atTop) (hO : O.Valid T d pick k)
    (hE : O.Exterior T pick k) (s : O.Out → ℝ)
    (hs : ∀ᵐ z ∂O.law.prod T.law,
      s z.1 = selectedSize (T.path (O.tree z.1 z.2)) (pick (T.path (O.tree z.1 z.2))))
    (hj : ∀ᵐ ω ∂T.law, ∃ j, pick (T.path ω) = some j ∧
      (S07.jumpEnumeration (T.path ω) j).isSome ∧ 0 < S07.jumpSize (T.path ω) j) :
    ∀ᵐ o ∂O.law, 0 < s o ∧
      Tendsto (fun n => (O.per n o : ℝ) / k n) atTop (𝓝 (s o)) ∧
      Tendsto (fun n => O.per n o) atTop atTop := by
  haveI := hT.1
  haveI := hO.2.1
  obtain ⟨N, -, hN⟩ := hE.1
  have hj' : ∀ᵐ z ∂O.law.prod T.law, ∃ j,
      pick (T.path (O.tree z.1 z.2)) = some j ∧
      (S07.jumpEnumeration (T.path (O.tree z.1 z.2)) j).isSome ∧
      0 < S07.jumpSize (T.path (O.tree z.1 z.2)) j := by
    apply ae_of_ae_map (p := fun ω => ∃ j, pick (T.path ω) = some j ∧
      (S07.jumpEnumeration (T.path ω) j).isSome ∧ 0 < S07.jumpSize (T.path ω) j)
      hO.2.2.2.2.1.aemeasurable
    rwa [hO.2.2.2.2.2.2.1]
  have hall : ∀ᵐ z ∂O.law.prod T.law, 0 < s z.1 ∧
      Tendsto (fun n => (O.per n z.1 : ℝ) / k n) atTop (𝓝 (s z.1)) ∧
      Tendsto (fun n => O.per n z.1) atTop atTop := by
    filter_upwards [hs, hj', hO.2.2.2.2.2.2.2,
      Measure.quasiMeasurePreserving_fst.ae hN] with z hs hj hz hN
    obtain ⟨j, hj, hp, hpos⟩ := hj
    have hpos' : 0 < s z.1 := by rw [hs, hj, selectedSize_some]; exact hpos
    have hr := open_perimeter_ratio_at hz (fun n C hC => (hN n).2 C hC |>.1) hj hp
    rw [← hs] at hr
    exact ⟨hpos', hr, positive_ratio_diverges hk hr hpos'⟩
  exact (Measure.ae_ae_of_ae_prod hall).mono fun o ho => ho.exists.choose_spec

#print axioms open_perimeter_ae
end CriticalFK.P493
