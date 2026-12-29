import CriticalFK.P661Entry
import CriticalFK.P142Measurable

/-! P661: the limit node at an address of the fan, and the convergence of the finite nodes to it at one sample. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P661
open S48 S08 I01

/-- Side and address in the fan of an address of I01. -/
def sideOf : List ℕ → Bool × List ℕ
  | [] => (false, [])
  | 0 :: a => (true, a)
  | (i + 1) :: a => (false, i :: a)

theorem sideAddress_sideOf (A : List ℕ) : sideAddress (sideOf A).1 (sideOf A).2 = A := by
  match A with
  | [] => rfl
  | 0 :: a => rfl
  | (i + 1) :: a => rfl

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- Place of the entry `j` on the rim at `a`, if it is still there. -/
def slotOf (Φ : FanSpace T Z) (z : Z) (a : List ℕ) (j : ℕ) : Option ℝ :=
  if entryAt Φ z a j ∈ Ioo (Φ.rim z a).lo (Φ.rim z a).hi then some (placeAt Φ z a j) else none

/-- The limit node at `a`; `r` is the length of the root, `d` the direction. -/
def nodeLim (Φ : FanSpace T Z) (birth : ℕ) (r : ℝ) (d : Bool) (z : Z) (a : List ℕ) : S12.PrimaryNode :=
  (birth, Φ.positive z a, d, (if Φ.Fresh z a then Φ.marks z a 0 else 0),
    ENNReal.ofReal (r * Φ.size z a * (Φ.path z a).1.toReal),
    ENNReal.ofReal ((r * Φ.size z a) ^ 2 * (T.disk (Φ.node z a)).totalArea), limPath (Φ.path z a) (r * Φ.size z a),
    (fun j => .inr ((slotOf Φ z a j).getD 1)),
    (fun j => .inr (orderOf (slotOf Φ z a j.unpair.1) (slotOf Φ z a j.unpair.2))))

/-- The numbers of the fan are in `(0,1)` and different. -/
def GoodMarks (Φ : FanSpace T Z) (z : Z) : Prop :=
  (∀ b j, Φ.marks z b j ∈ Ioo (0 : ℝ) 1) ∧ ∀ b, Function.Injective (Φ.marks z b)

theorem rate_ne {v : List ℕ → S07.CornerPath} : ∀ (a b : List ℕ) (R : Rim), R.rate ≠ 0 → (rimFrom v b R a).rate ≠ 0
  | [], _, _, h => h
  | i :: a, b, R, h => by
    refine rate_ne a _ _ ?_
    unfold Rim.child
    split
    · exact one_ne_zero
    · rename_i j hj
      split_ifs
      · exact one_ne_zero
      · have hJ : S07.sideJump (v b) j.2 j.1 ≠ 0 := ((P142.isJumpEnumeration.2 (v b)).1 j |>.2 ⟨_, hj⟩).2.2
        unfold Rim.pass
        dsimp only
        split_ifs
        · exact div_ne_zero h (abs_ne_zero.2 hJ)
        · exact one_ne_zero

theorem place_injective {Φ : FanSpace T Z} (h0 : Φ.start = none) {z : Z} (hm : GoodMarks Φ z) {a : List ℕ} {i j : ℕ}
    (h : placeAt Φ z a i = placeAt Φ z a j) : i = j := by
  suffices e : entryAt Φ z a i = entryAt Φ z a j by
    have := hm.2 _ e; omega
  unfold placeAt at h
  split_ifs at h
  · obtain ⟨n, hn⟩ := Int.fract_eq_fract.1 h
    have h1 : entryAt Φ z a i ∈ Ioo (0 : ℝ) 1 := hm.1 _ _
    have h2 : entryAt Φ z a j ∈ Ioo (0 : ℝ) 1 := hm.1 _ _
    have h3 : (n : ℝ) < 1 := by linarith [h1.2, h2.1]
    have h4 : (-1 : ℝ) < n := by linarith [h1.1, h2.2]
    have h5 : n < 1 := by exact_mod_cast h3
    have h6 : -1 < n := by exact_mod_cast h4
    have h7 : n = 0 := by omega
    rw [h7] at hn
    push_cast at hn; linarith
  · have hr : (Φ.rim z a).rate ≠ 0 := rate_ne a _ _ (by rw [h0]; exact one_ne_zero)
    have := mul_right_cancel₀ hr h
    linarith

theorem label_val {o : Option ℕ} {t : ℕ} (h : o = some t) (f : ℕ → ℝ) :
    (match o with | none => (.inl () : Unit ⊕ ℝ) | some s => .inr (f s)) = .inr (f t) := by rw [h]

theorem order_val {o o' : Option ℕ} {s t : ℕ} (h : o = some s) (h' : o' = some t) (g : ℕ → ℕ → ℕ) :
    (match o, o' with | some s, some t => (.inr (g s t) : Unit ⊕ ℕ) | _, _ => .inl ()) = .inr (g s t) := by rw [h, h']

section one
variable {Φ : FanSpace T Z} {z : Z} {a : List ℕ} {r : ℝ} {d : Bool} {P unit : ℕ → ℝ} {k : ℕ → ℕ} {x : ∀ j, FiniteSample (k j)}
  {c : ∀ j, FanCaller (ST1.representative (x j).1.1)}
  {place : ∀ j, ST1.FlagSphere (ST1.representative (x j).1.1).1.val → ST3.Sphere} {emb : ℂ → ST3.Sphere}

theorem near_two {ε : ℝ} {n : ℕ} {b w v} (h : PathNearLate ε n b w v) (hv : ε < v.1.toReal) : 2 ≤ n := by
  by_contra hn
  have h1 : F05.peelingTime n = 0 := by
    have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl <;> simp [F05.peelingTime]
  have h2 := h.2
  rw [h1, div_zero, zero_sub, abs_neg] at h2
  exact absurd ((le_abs_self _).trans_lt h2) (not_lt.2 hv.le)

/-- **The node limit**, for callers which are near for every `ε`. -/
theorem callerNode_tendsto (h0 : Φ.start = none) (hP : Tendsto P atTop atTop) (hr : 0 ≤ r * Φ.size z a)
    (hv : S07.CornerRegular (Φ.path z a)) (hm : GoodMarks Φ z) (birth : ℕ)
    (hd : ∀ᶠ j in atTop, callerDirection (x j) (c j) = d)
    (H : ∀ ε > 0, ∀ᶠ j in atTop, CallerNear Φ ε (P j) (unit j) r (x j) (place j) emb (c j) z a True) :
    Tendsto (fun j => callerNode (x j) (c j) birth (P j) (unit j)) atTop (𝓝 (nodeLim Φ birth r d z a)) := by
  have hv0 : 0 < (Φ.path z a).1.toReal := ENNReal.toReal_pos hv.1.ne' hv.2.1.ne
  have hN : ∀ ε > 0, ∀ᶠ j in atTop, PathNearLate ε (c j).disk.filling.1 (callerSplit (x j) (c j)) (callerSteps (x j) (c j)) (Φ.path z a) :=
    fun ε hε => (H ε hε).mono fun j h => h.2.2.2.2.2.2.2.2.2 trivial
  have hk : ∀ᶠ j in atTop, 2 ≤ (c j).disk.filling.1 := (hN _ (half_pos hv0)).mono fun j h => near_two h (half_lt_self hv0)
  have near : ∀ {f : ℕ → ℝ} {l : ℝ}, (∀ ε > 0, ∀ᶠ j in atTop, |f j - l| < ε) → Tendsto f atTop (𝓝 l) := fun {f l} h =>
    Metric.tendsto_nhds.2 h
  have hL : Tendsto (fun j => ((c j).disk.filling.1 : ℝ) / P j) atTop (𝓝 (r * Φ.size z a)) :=
    near fun ε hε => (H ε hε).mono fun j h => h.1
  have hrun := Eventually.of_forall (f := atTop) fun j => callerSides_run (x j) (c j)
  -- the slots of the list
  have hs : ∀ i, ∀ᶠ j in atTop, (c j).targetAt (x j) i = some (((c j).targetAt (x j) i).getD 0) := fun i => by
    filter_upwards [H (1 / (i + 1)) (by positivity)] with j h
    obtain ⟨t, h1, -⟩ := h.2.2.2.2.2.2.2.2.1 i (by rw [one_div_one_div]; linarith) fun _ => by
      rw [h0]; exact hm.1 _ _
    simp [h1]
  let idx : ℕ → ℕ → ℕ := fun i j => (c j).disk.boundary.idxOf (((c j).targetAt (x j) i).getD 0)
  have hslot : ∀ i, match slotOf Φ z a i with
      | some y => (∀ᶠ j in atTop, idx i j < (c j).disk.filling.1) ∧ Tendsto (fun j => (idx i j : ℝ) / (c j).disk.filling.1) atTop (𝓝 y)
      | none => ∀ᶠ j in atTop, idx i j = (c j).disk.filling.1 := fun i => by
    have he : ∀ ε > 0, ∀ᶠ j in atTop, if entryAt Φ z a i ∈ Ioo (Φ.rim z a).lo (Φ.rim z a).hi then
        ((c j).targetAt (x j) i).getD 0 ∈ (c j).disk.boundary ∧ |(idx i j : ℝ) / (c j).disk.filling.1 - placeAt Φ z a i| < ε
        else ((c j).targetAt (x j) i).getD 0 ∉ (c j).disk.boundary := fun ε hε => by
      have hε' : 0 < min ε (1 / (i + 1)) := by positivity
      filter_upwards [H _ hε'] with j h
      obtain ⟨t, h1, h2⟩ := h.2.2.2.2.2.2.2.2.1 i (by
        refine lt_of_lt_of_le ?_ (one_div_le_one_div_of_le hε' (min_le_right _ _))
        rw [one_div_one_div]; linarith) fun _ => by rw [h0]; exact hm.1 _ _
      simp only [idx, h1, Option.getD_some]
      split_ifs at h2 ⊢ with h3
      · exact ⟨h2.1, h2.2.trans_le (min_le_left _ _)⟩
      · exact h2
    unfold slotOf
    split_ifs with h3
    · simp only [h3, ite_true] at he
      exact ⟨(he 1 one_pos).mono fun j h => idx_in _ h.1, near fun ε hε => (he ε hε).mono fun j h => h.2⟩
    · simp only [h3, ite_false] at he
      exact (he 1 one_pos).mono fun j h => idx_out _ h
  refine tendsto_const_nhds.prodMk_nhds (Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_
    (Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_ ?_)))))))
  · exact tendsto_const_nhds.congr' ((H 1 one_pos).mono fun j h => h.2.2.2.2.1.symm)
  · exact tendsto_const_nhds.congr' (hd.mono fun j h => h.symm)
  · by_cases hf : Φ.Fresh z a
    · simp only [hf, ite_true]
      refine (near fun ε hε => (H ε hε).mono fun j h => h.2.2.2.2.2.2.1).congr' ?_
      filter_upwards [H 1 one_pos, hk] with j h1 h2
      have h3 : (c j).fresh = true := by rw [h1.2.2.2.1]; simpa using hf
      rw [ite_eq_left ⟨h3, by omega⟩]
    · simp only [hf, ite_false]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [H 1 one_pos] with j h1
      have h3 : (c j).fresh = false := by rw [h1.2.2.2.1]; simpa using hf
      simp [h3]
  · have h1 := lifetime_tendsto hP hk hL hN
    refine ((ENNReal.continuous_ofReal.tendsto _).comp h1).congr fun j => ?_
    simp [callerSteps]
  · exact (ENNReal.continuous_ofReal.tendsto _).comp (near fun ε hε => (H ε hε).mono fun j h => h.2.1)
  · simp only [callerPath_eq]
    exact sidesPath_tendsto hP hk hr hL hv hrun hN
  · refine tendsto_pi_nhds.2 fun i => ?_
    have h1 : Tendsto (fun j => (idx i j : ℝ) / (c j).disk.filling.1) atTop (𝓝 ((slotOf Φ z a i).getD 1)) := by
      have h2 := hslot i
      cases h3 : slotOf Φ z a i with
      | some y => rw [h3] at h2; exact h2.2
      | none =>
        rw [h3] at h2
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [h2, hk] with j h4 h5
        have : ((c j).disk.filling.1 : ℝ) ≠ 0 := by positivity
        rw [h4, div_self this]; rfl
    refine ((continuous_inr.tendsto _).comp h1).congr' ?_
    filter_upwards [hs i] with j h4
    exact (label_val h4 fun s => (((c j).disk.boundary.idxOf s : ℕ) : ℝ) / (c j).disk.filling.1).symm
  · refine tendsto_pi_nhds.2 fun i => ?_
    refine tendsto_const_nhds.congr' ?_
    have hne : ∀ p q, slotOf Φ z a i.unpair.1 = some p → slotOf Φ z a i.unpair.2 = some q → p = q →
        ∀ j, idx i.unpair.1 j = idx i.unpair.2 j := by
      intro p q h1 h2 h3 j
      have : i.unpair.1 = i.unpair.2 := by
        unfold slotOf at h1 h2
        split_ifs at h1 h2
        exact place_injective h0 hm ((Option.some.inj h1).trans (h3.trans (Option.some.inj h2).symm))
      rw [this]
    filter_upwards [hs i.unpair.1, hs i.unpair.2, order_tendsto (n := fun j => (c j).disk.filling.1) (hk.mono fun j h => by omega)
      (hslot i.unpair.1) (hslot i.unpair.2) hne] with j h1 h2 h3
    exact (congrArg Sum.inr h3.symm).trans (order_val h1 h2 fun s t =>
      if (c j).disk.boundary.idxOf s ≤ (c j).disk.boundary.idxOf t then 0 else 1).symm

end one

end CriticalFK.P661
