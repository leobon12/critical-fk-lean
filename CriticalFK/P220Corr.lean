import CriticalFK.P220DepthBounds
import CriticalFK.P220GraphBridge
import CriticalFK.P221LocalSupport
import CriticalFK.P209Loops
import CriticalFK.P208LocalGerms

/-! Correspondence of the walls of two samples which show the same portions in an open set.
A wall is followed by its parity and by any one of its visible points. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open IGBlueprint hiding Wall
open scoped Classical Topology
namespace CriticalFK.P220
open S11 S10

theorem wallTrace_some {S : WallSystem} {i : ℕ} {z : Sph} (h : z ∈ wallTrace S i) :
    ∃ W, S i = some W ∧ wallTrace S i = W.loop.trace := by
  cases hi : S i with
  | none => simp [wallTrace, hi] at h
  | some W => exact ⟨W, rfl, by simp [wallTrace, hi]⟩

/-- Every point of a simple loop lies on a small nontrivial portion of the loop. -/
theorem small_portion {a : ST3.Loop} (ha : a.IsSimple) {z : Sph} (hz : z ∈ a.trace)
    {O : Set Sph} (hO : IsOpen O) (hzO : z ∈ O) :
    ∃ c : Curve, c.Nontrivial ∧ z ∈ c.trace ∧ c.trace ⊆ a.trace ∩ O := by
  obtain ⟨η, rfl, hη⟩ := ha
  rw [ST3.trace_loopOf] at hz ⊢
  obtain ⟨θ, rfl⟩ := hz
  let f : ℝ → Sph := fun t => η (θ + (t : AddCircle (1 : ℝ)))
  have hf : Continuous f := η.continuous.comp
    (continuous_const.add (AddCircle.continuous_mk' 1))
  have h0 : f 0 = η θ := by simp [f]
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (hO.preimage hf) 0 (by simpa [h0] using hzO)
  set δ : ℝ := min (ε / 2) (1 / 2)
  have hδ : 0 < δ := by positivity
  let p : RawCurve := ⟨fun u => f (δ * u), hf.comp (by fun_prop)⟩
  refine ⟨Curve.ofRaw p, ?_, ?_, ?_⟩
  · rw [Curve.Nontrivial, IGBlueprint.Lib.N19_2.trace_ofRaw]
    refine ⟨p 0, mem_range_self _, p 1, mem_range_self _, fun h => ?_⟩
    have h1 : θ + ((δ * ((0 : unitInterval) : ℝ) : ℝ) : AddCircle (1 : ℝ)) =
        θ + ((δ * ((1 : unitInterval) : ℝ) : ℝ) : AddCircle (1 : ℝ)) := hη h
    have h2 := add_left_cancel h1
    have hd : δ ≤ 1 / 2 := min_le_right _ _
    have h3 := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
      (by norm_num) (by constructor <;> simp <;> linarith)).1 h2
    simp at h3
    exact hδ.ne h3
  · rw [IGBlueprint.Lib.N19_2.trace_ofRaw]
    exact ⟨0, by simp [p, h0]⟩
  · rw [IGBlueprint.Lib.N19_2.trace_ofRaw]
    rintro _ ⟨u, rfl⟩
    refine ⟨mem_range_self _, hb ?_⟩
    have hd : δ ≤ ε / 2 := min_le_left _ _
    have hu0 := u.2.1
    have hu1 := u.2.2
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith

/-- `T` sees every portion of `S` inside `U` on a wall of the same parity. -/
structure Follows (U : Set Sph) (S T : WallSystem) : Prop where
  uniq : ∀ i j z, i % 2 = j % 2 → z ∈ wallTrace T i → z ∈ wallTrace T j → i = j
  move : ∀ (a : Curve) i, a.trace ⊆ wallTrace S i → a.trace ⊆ U →
    ∃ j, j % 2 = i % 2 ∧ a.trace ⊆ wallTrace T j

theorem comparison_slot (J : AuxiliaryField) (i : ℕ) :
    comparisonWalls J i = walls (decide (i % 2 = 0)) J (i / 2) := by
  by_cases h : i % 2 = 0 <;> simp [comparisonWalls, h]

theorem comparison_unique {J : AuxiliaryField} (hJ : ∀ p, ValidSystem p (walls p J))
    {i j : ℕ} {z : Sph} (hij : i % 2 = j % 2) (hi : z ∈ wallTrace (comparisonWalls J) i)
    (hj : z ∈ wallTrace (comparisonWalls J) j) : i = j := by
  obtain ⟨W, hW, htW⟩ := wallTrace_some hi
  obtain ⟨V, hV, htV⟩ := wallTrace_some hj
  rw [comparison_slot] at hW hV
  rw [← hij] at hV
  have h := P208.wall_eq_of_common_point (hJ _) ⟨_, hW⟩ ⟨_, hV⟩ (htW ▸ hi) (htV ▸ hj)
  have h2 := (hJ _).2.1 _ _ _ _ hW hV (congrArg _ h)
  omega

theorem follows_comparison {U : Set Sph} (hU : IsOpen U) {J J' : AuxiliaryField}
    (hJ : ∀ p, ValidSystem p (walls p J)) (hJ' : ∀ p, ValidSystem p (walls p J'))
    (h : ∀ p, SameLocalWalls U (walls p J) (walls p J')) :
    Follows U (comparisonWalls J) (comparisonWalls J') := by
  refine ⟨fun i j z => comparison_unique hJ', ?_⟩
  have key : ∀ (a : Curve) i, a.Nontrivial → a.trace ⊆ wallTrace (comparisonWalls J) i →
      a.trace ⊆ U → ∃ j, j % 2 = i % 2 ∧ a.trace ⊆ wallTrace (comparisonWalls J') j := by
    intro a i ha hai haU
    obtain ⟨W, hW, htW⟩ := wallTrace_some (hai (curve_start_mem a))
    have hW' := hW
    rw [comparison_slot] at hW'
    have hl := P221.localPortion_of_contained_trace hU ha haU hW'
      (by simpa [wallTrace, hW'] using htW ▸ hai)
    obtain ⟨-, -, V, ⟨k, hk⟩, hV, -⟩ := (h _ _ _ _).1 hl
    refine ⟨2 * k + i % 2, by omega, ?_⟩
    have hs : comparisonWalls J' (2 * k + i % 2) = some V := by
      rw [comparison_slot, show (2 * k + i % 2) % 2 = i % 2 by omega,
        show (2 * k + i % 2) / 2 = k by omega]
      exact hk
    simpa [wallTrace, hs] using hV
  intro a i hai haU
  by_cases ha : a.Nontrivial
  · exact key a i ha hai haU
  · have hs := curve_start_mem a
    have hsub : a.trace = {a.start} :=
      (not_nontrivial_iff.1 ha).eq_singleton_of_mem hs
    obtain ⟨W, hW, htW⟩ := wallTrace_some (hai hs)
    have hW' := hW
    rw [comparison_slot] at hW'
    obtain ⟨c, hc, hzc, hcs⟩ := small_portion ((hJ _).1 W ⟨_, hW'⟩).1.1
      (htW ▸ hai hs) hU (haU hs)
    obtain ⟨j, hj, hcj⟩ := key c i hc (htW ▸ fun x hx => (hcs hx).1) (fun x hx => (hcs hx).2)
    exact ⟨j, hj, by rw [hsub]; exact singleton_subset_iff.2 (hcj hzc)⟩

theorem Follows.point {U : Set Sph} {S T : WallSystem} (h : Follows U S T) {i : ℕ} {z : Sph}
    (hz : z ∈ wallTrace S i) (hU : z ∈ U) : ∃ j, j % 2 = i % 2 ∧ z ∈ wallTrace T j := by
  let c := Curve.ofRaw (ContinuousMap.const _ z)
  have hc : c.trace = {z} := by simp [c, IGBlueprint.Lib.N19_2.trace_ofRaw]
  obtain ⟨j, hj, hs⟩ := h.move c i (by rw [hc]; simpa) (by rw [hc]; simpa)
  exact ⟨j, hj, hs (by rw [hc]; rfl)⟩

/-- A route inside `K ⊆ U` is seen in the other sample, at no larger cost. -/
theorem Follows.route {U K : Set Sph} {S T : WallSystem} (h : Follows U S T) (hK : K ⊆ U)
    {x y x' y' : WallPoint} {r : List WallArc} (hr : IsLocalRoute S K x y r)
    (hx : x'.2 = x.2 ∧ x'.1 % 2 = x.1 % 2 ∧ x'.2 ∈ wallTrace T x'.1)
    (hy : y'.2 = y.2 ∧ y'.1 % 2 = y.1 % 2 ∧ y'.2 ∈ wallTrace T y'.1) :
    ∃ r', IsLocalRoute T K x' y' r' ∧ routeCost r' ≤ routeCost r := by
  rcases hr with ⟨rfl, rfl, hxK, hxS⟩ | ⟨a, b, ha, hb, hav, hbv, has, hbf, hi, hc⟩
  · have he : x' = y' := Prod.ext
      (h.uniq _ _ x'.2 (hx.2.1.trans hy.2.1.symm) hx.2.2 (hx.1.trans hy.1.symm ▸ hy.2.2))
      (hx.1.trans hy.1.symm)
    exact ⟨[], Or.inl ⟨rfl, he, hx.1 ▸ hxK, hx.2.2⟩, le_rfl⟩
  · have hmv : ∀ c : WallArc, ∃ j, c ∈ r → j % 2 = c.vertex % 2 ∧ c.arc.trace ⊆ wallTrace T j := by
      intro c
      by_cases hcr : c ∈ r
      · obtain ⟨j, hj⟩ := h.move c.arc c.vertex (hi c hcr).1 ((hi c hcr).2.trans hK)
        exact ⟨j, fun _ => hj⟩
      · exact ⟨0, fun h => absurd h hcr⟩
    choose f hf using hmv
    let g : WallArc → WallArc := fun c => ⟨f c, c.arc⟩
    have hchain : ∀ l : List WallArc, (∀ c ∈ l, c ∈ r) → ArcChain l →
        ArcChain (l.map g) ∧ routeCost (l.map g) ≤ routeCost l := by
      intro l
      induction l with
      | nil => intro _ _; exact ⟨trivial, le_rfl⟩
      | cons c l ih =>
        cases l with
        | nil => intro _ _; exact ⟨trivial, le_rfl⟩
        | cons e l =>
          intro hl hcl
          obtain ⟨h1, h2⟩ := ih (fun c hc => hl c (List.mem_cons_of_mem _ hc)) hcl.2
          refine ⟨⟨hcl.1, h1⟩, ?_⟩
          have hce := hf c (hl c (by simp))
          have hee := hf e (hl e (by simp))
          have hle : (if f c = f e then 0 else 1) ≤ if c.vertex = e.vertex then 0 else 1 := by
            by_cases hv : c.vertex = e.vertex
            · rw [ite_eq_left hv, ite_eq_left (h.uniq _ _ c.arc.finish (by omega)
                (hce.2 (curve_finish_mem _)) (hcl.1 ▸ hee.2 (curve_start_mem _)))]
            · rw [ite_eq_right hv]; split_ifs <;> omega
          exact Nat.add_le_add hle h2
    have har := List.mem_of_head? ha
    have hbr := List.mem_of_getLast? hb
    obtain ⟨h1, h2⟩ := hchain r (fun _ h => h) hc
    refine ⟨r.map g, Or.inr ⟨g a, g b, by simp [ha], by simp [hb], ?_, ?_,
      has.trans hx.1.symm, hbf.trans hy.1.symm, ?_, h1⟩, h2⟩
    · exact h.uniq _ _ x'.2 (by rw [hx.2.1, ← hav]; exact (hf a har).1)
        ((hf a har).2 (by rw [hx.1, ← has]; exact curve_start_mem _)) hx.2.2
    · exact h.uniq _ _ y'.2 (by rw [hy.2.1, ← hbv]; exact (hf b hbr).1)
        ((hf b hbr).2 (by rw [hy.1, ← hbf]; exact curve_finish_mem _)) hy.2.2
    · intro c hc
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hc
      exact ⟨(hf e he).2, (hi e he).2⟩

theorem Follows.distance {U K : Set Sph} {S T : WallSystem} (h : Follows U S T) (hK : K ⊆ U)
    {x y x' y' : WallPoint}
    (hx : x'.2 = x.2 ∧ x'.1 % 2 = x.1 % 2 ∧ x'.2 ∈ wallTrace T x'.1)
    (hy : y'.2 = y.2 ∧ y'.1 % 2 = y.1 % 2 ∧ y'.2 ∈ wallTrace T y'.1) :
    localWallDistance T K x' y' ≤ localWallDistance S K x y := by
  apply le_iInf
  rintro ⟨r, hr⟩
  obtain ⟨r', hr', hc⟩ := h.route hK hr hx hy
  exact (iInf_le _ (⟨r', hr'⟩ : {r // IsLocalRoute T K x' y' r})).trans (by exact_mod_cast hc)

end CriticalFK.P220
