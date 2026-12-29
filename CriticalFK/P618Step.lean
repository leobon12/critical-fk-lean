import CriticalFK.P618First
import CriticalFK.P38ExpectedNode
import CriticalFK.P38PointCells

/-! P618: one step of the exploration around 0, for functions of the domain, the height and the field in it. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace IGBlueprint
open scoped ENNReal Classical

namespace CriticalFK.P618
open S10 P38

/-- Functions of a domain, a height and a field. -/
abbrev LocalFn := (V : Window) → ℝ → Fld V → ℝ≥0∞

/-- Bounded simply connected domains around 0. -/
def Good (U : Window) : Prop := S43.BoundedDisk U ∧ (0 : ℂ) ∈ points U

/-- Restriction to domains around 0. -/
def at0 (F : LocalFn) : LocalFn := fun V d k => if (0 : ℂ) ∈ points V then F V d k else 0

/-- `F` in the cell of 0. -/
def stepF (F : LocalFn) : LocalFn := fun U c k => ∑' i : ℕ, nodeFunction (at0 F) [i] U c k

/-- A function of the domain. -/
def cst (H : Window → ℝ≥0∞) : LocalFn := fun V _ _ => H V

theorem meas_cst {H : Window → ℝ≥0∞} (hH : Measurable H) : MeasurableLocalFunction (cst H) := fun W =>
  Measurable.ite (measurable_fst (Lib.N25_1.measurableSet_le_window W)) (hH.comp measurable_fst) measurable_const

theorem meas_at0 {F : LocalFn} (hF : MeasurableLocalFunction F) : MeasurableLocalFunction (at0 F) := by
  intro W
  have hz : MeasurableSet {p : Window × ℝ × Fld W | (0 : ℂ) ∈ points p.1} :=
    (measurable_fst.prodMk measurable_const) MoT.S05M2.meas_mem
  have e : (fun p : Window × ℝ × Fld W => if p.1 ≤ W then at0 F p.1 p.2.1 (restrictField p.1 p.2.2) else 0) =
      {p : Window × ℝ × Fld W | (0 : ℂ) ∈ points p.1}.indicator
        fun p => if p.1 ≤ W then F p.1 p.2.1 (restrictField p.1 p.2.2) else 0 := by
    funext p
    by_cases h0 : (0 : ℂ) ∈ points p.1
    · rw [indicator_of_mem (show p ∈ {p : Window × ℝ × Fld W | (0 : ℂ) ∈ points p.1} from h0)]
      simp only [at0, if_pos h0]
    · rw [indicator_of_notMem (show p ∉ {p : Window × ℝ × Fld W | (0 : ℂ) ∈ points p.1} from h0)]
      simp only [at0, if_neg h0, ite_self]
  rw [e]
  exact (hF W).indicator hz

theorem meas_add {F G : LocalFn} (hF : MeasurableLocalFunction F) (hG : MeasurableLocalFunction G) :
    MeasurableLocalFunction fun V d k => F V d k + G V d k := by
  intro W
  convert (hF W).add (hG W) using 1
  funext p
  simp only [Pi.add_apply]
  split_ifs <;> simp

theorem meas_comp {F : LocalFn} (hF : MeasurableLocalFunction F) {φ : ℝ≥0∞ → ℝ≥0∞} (hφ : Measurable φ) :
    MeasurableLocalFunction fun V d k => φ (F V d k) := by
  intro W
  have hs : MeasurableSet {p : Window × ℝ × Fld W | p.1 ≤ W} := measurable_fst (Lib.N25_1.measurableSet_le_window W)
  have e : (fun p : Window × ℝ × Fld W => if p.1 ≤ W then φ (F p.1 p.2.1 (restrictField p.1 p.2.2)) else 0) =
      {p : Window × ℝ × Fld W | p.1 ≤ W}.indicator
        (φ ∘ fun p => if p.1 ≤ W then F p.1 p.2.1 (restrictField p.1 p.2.2) else 0) := by
    funext p
    by_cases h0 : p.1 ≤ W
    · rw [indicator_of_mem (show p ∈ {p : Window × ℝ × Fld W | p.1 ≤ W} from h0)]
      simp only [Function.comp_apply, if_pos h0]
    · rw [indicator_of_notMem (show p ∉ {p : Window × ℝ × Fld W | p.1 ≤ W} from h0)]
      simp only [if_neg h0]
  rw [e]
  exact (hφ.comp (hF W)).indicator hs

theorem meas_step (h : S43.U6_1a) {F : LocalFn} (hF : MeasurableLocalFunction F) : MeasurableLocalFunction (stepF F) := by
  intro W
  have := Measurable.ennreal_tsum fun i => measurable_nodeFunction h.1 (meas_at0 hF) [i] W
  convert this using 1
  funext p
  unfold stepF
  split_ifs <;> simp

theorem node_one (F : LocalFn) (U : Window) (c : ℝ) (k : Fld U) (i : ℕ) :
    nodeFunction (at0 F) [i] U c k = if (0 : ℂ) ∈ points (cell U (rootLayer U c k) i) then
      F (cell U (rootLayer U c k) i) ((rootLayer U c k).label i) (restrictField (cell U (rootLayer U c k) i) k) else 0 := by
  have e := nodeFunction_singleton_append (at0 F) U c k [] i
  rw [List.nil_append] at e
  have e2 : ∀ (V : Window) (d : ℝ) (m : Fld V), nodeFunction (at0 F) [] V d m = at0 F V d m := by
    intro V d m
    have h1 : restrictField (U := V) V m = m := P202.restrict_self m
    unfold nodeFunction
    simp only [nodeState]
    rw [h1, if_pos (show ActiveNode V d m [] from trivial)]
  rw [e]
  simp only [cellFunction, e2, at0]
  by_cases h0 : (0 : ℂ) ∈ points (cell U (rootLayer U c k) i)
  · rw [if_pos (P202.index_of_mem h0), if_pos h0]
  · simp only [if_neg h0, ite_self]

/-- Value at the cell which contains 0. -/
theorem step_eq (F : LocalFn) {U : Window} {c : ℝ} {k : Fld U} {n : ℕ} (hn : (0 : ℂ) ∈ points (cell U (rootLayer U c k) n)) :
    stepF F U c k = F (cell U (rootLayer U c k) n) ((rootLayer U c k).label n) (restrictField (cell U (rootLayer U c k) n) k) := by
  unfold stepF
  rw [tsum_eq_single n, node_one, if_pos hn]
  intro j hj
  rw [node_one, if_neg]
  exact fun h => hj (P202.cell_unique h hn)

/-- Expected value of a function of the next cell. -/
def nxt (H : Window → ℝ≥0∞) (U : Window) (c : ℝ) : ℝ≥0∞ := ∫⁻ k, H (cell0 U (rootLayer U c k)) ∂gffLaw U fun _ => c

/-- Expected value. -/
def ev (F : LocalFn) (U : Window) (c : ℝ) : ℝ≥0∞ := ∫⁻ k, F U c k ∂gffLaw U fun _ => c

theorem prob_gff {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) : IsProbabilityMeasure (gffLaw U fun _ => c) :=
  IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw (P202.admissible_of_dirichlet (Or.inl hU))
    ((locallyIntegrable_const _).locallyIntegrableOn _)

theorem step_cst (h : S43.U6_1a) {U : Window} (hU : Good U) (c : ℝ) (H : Window → ℝ≥0∞) :
    ev (stepF (cst H)) U c = nxt H U c := by
  refine lintegral_congr_ae ?_
  filter_upwards [good_root h hU.1 hU.2 c] with k hk
  obtain ⟨n, -, h0, he, -⟩ := hk
  rw [step_eq _ h0, ← he, cst]

theorem step_mono (h : S43.U6_1a) {F G : LocalFn} (hF : MeasurableLocalFunction F) (hG : MeasurableLocalFunction G)
    (hfg : ∀ V, Good V → ∀ d, ev F V d ≤ ev G V d) {U : Window} (hU : Good U) (c : ℝ) :
    ev (stepF F) U c ≤ ev (stepF G) U c := by
  have hm : ∀ {F : LocalFn}, MeasurableLocalFunction F → ∀ i, Measurable (nodeFunction (at0 F) [i] U c) := fun hF i =>
    measurable_localFunction_at (measurable_nodeFunction h.1 (meas_at0 hF) [i]) U c
  unfold ev stepF
  rw [lintegral_tsum fun i => (hm hF i).aemeasurable, lintegral_tsum fun i => (hm hG i).aemeasurable]
  refine ENNReal.tsum_le_tsum fun i => nodeFunction_expectation_le h.1 (B := U) (meas_at0 hF) (meas_at0 hG) ?_ [i] U hU.1 le_rfl c
  intro V hV _ d
  by_cases h0 : (0 : ℂ) ∈ points V
  · simp only [at0, if_pos h0]
    exact hfg V ⟨hV, h0⟩ d
  · simp only [at0, if_neg h0, lintegral_zero, le_refl]

theorem ev_cst {U : Window} (hU : Good U) (c : ℝ) (H : Window → ℝ≥0∞) : ev (cst H) U c = H U := by
  have := prob_gff hU.1 c
  simp [ev, cst]

theorem step_le (h : S43.U6_1a) {F : LocalFn} (hF : MeasurableLocalFunction F) {H : Window → ℝ≥0∞} (hH : Measurable H)
    (hfg : ∀ V, Good V → ∀ d, ev F V d ≤ H V) {U : Window} (hU : Good U) (c : ℝ) : ev (stepF F) U c ≤ nxt H U c := by
  rw [← step_cst h hU]
  exact step_mono h hF (meas_cst hH) (fun V hV d => (hfg V hV d).trans_eq (ev_cst hV d H).symm) hU c

theorem step_ge (h : S43.U6_1a) {F : LocalFn} (hF : MeasurableLocalFunction F) {H : Window → ℝ≥0∞} (hH : Measurable H)
    (hfg : ∀ V, Good V → ∀ d, H V ≤ ev F V d) {U : Window} (hU : Good U) (c : ℝ) : nxt H U c ≤ ev (stepF F) U c := by
  rw [← step_cst h hU]
  exact step_mono h (meas_cst hH) hF (fun V hV d => (ev_cst hV d H).trans_le (hfg V hV d)) hU c

/-- Sum of `g` over the next `N` cells around 0. -/
def Z (g : Window → ℝ≥0∞) : ℕ → LocalFn
  | 0 => fun _ _ _ => 0
  | N + 1 => stepF fun V d k => cst g V d k + Z g N V d k

/-- `w` at the cell number `N`. -/
def At (w : Window → ℝ≥0∞) : ℕ → LocalFn
  | 0 => cst w
  | N + 1 => stepF (At w N)

theorem meas_Z (h : S43.U6_1a) {g : Window → ℝ≥0∞} (hg : Measurable g) : ∀ N, MeasurableLocalFunction (Z g N)
  | 0 => fun W => by simpa [Z] using (measurable_const : Measurable fun _ : Window × ℝ × Fld W => (0 : ℝ≥0∞))
  | N + 1 => meas_step h (meas_add (meas_cst hg) (meas_Z h hg N))

theorem meas_At (h : S43.U6_1a) {w : Window → ℝ≥0∞} (hw : Measurable w) : ∀ N, MeasurableLocalFunction (At w N)
  | 0 => meas_cst hw
  | N + 1 => meas_step h (meas_At h hw N)

theorem ev_add {U : Window} (hU : Good U) (c : ℝ) (H : Window → ℝ≥0∞) (F : LocalFn) :
    ev (fun V d k => cst H V d k + F V d k) U c = H U + ev F U c := by
  have := prob_gff hU.1 c
  unfold ev cst
  rw [lintegral_add_left measurable_const]
  simp

/-- **Supersolutions** bound the expected sums. -/
theorem Z_le (h : S43.U6_1a) {g J : Window → ℝ≥0∞} (hg : Measurable g) (hJ : Measurable J)
    (hs : ∀ V, Good V → ∀ d, nxt (fun W => g W + J W) V d ≤ J V) : ∀ N, ∀ U, Good U → ∀ c, ev (Z g N) U c ≤ J U
  | 0, U, _, c => by simp [ev, Z]
  | N + 1, U, hU, c => by
    refine (step_le h (meas_add (meas_cst hg) (meas_Z h hg N)) (hg.add hJ) (fun V hV d => ?_) hU c).trans (hs U hU c)
    rw [ev_add hV]
    exact add_le_add le_rfl (Z_le h hg hJ hs N V hV d)

/-- Second moments. -/
theorem Z_sq (h : S43.U6_1a) {g J : Window → ℝ≥0∞} (hg : Measurable g) (hJ : Measurable J) (hg1 : ∀ V, g V ≤ 1)
    {C : ℝ≥0∞} (hC : ∀ V, Good V → J V ≤ C)
    (hs : ∀ V, Good V → ∀ d, nxt (fun W => g W + J W) V d ≤ J V) :
    ∀ N, ∀ U, Good U → ∀ c, ev (fun V d k => Z g N V d k ^ 2) U c ≤ (1 + 2 * C) * J U
  | 0, U, _, c => by simp [ev, Z]
  | N + 1, U, hU, c => by
    have hm := meas_add (meas_cst hg) (meas_Z h hg N)
    have e : ev (fun V d k => Z g (N + 1) V d k ^ 2) U c = ev (stepF fun V d k => (cst g V d k + Z g N V d k) ^ 2) U c := by
      refine lintegral_congr_ae ?_
      filter_upwards [good_root h hU.1 hU.2 c] with k hk
      obtain ⟨n, -, h0, -⟩ := hk
      simp only [Z]
      rw [step_eq _ h0, step_eq _ h0]
    rw [e]
    have hH : Measurable fun W => (1 + 2 * C) * (g W + J W) := (hg.add hJ).const_mul _
    refine (step_le h (meas_comp hm (measurable_id.pow_const 2)) hH (fun V hV d => ?_) hU c).trans ?_
    · have h1 : ∀ k, (cst g V d k + Z g N V d k) ^ 2 ≤ g V + (2 * Z g N V d k * g V + Z g N V d k ^ 2) := by
        intro k
        have : (cst g V d k + Z g N V d k) ^ 2 = g V * g V + (2 * Z g N V d k * g V + Z g N V d k ^ 2) := by
          unfold cst; ring
        rw [this]
        exact add_le_add ((mul_le_mul_right (hg1 V) _).trans_eq (mul_one _)) le_rfl
      have mZ : Measurable (Z g N V d) := measurable_localFunction_at (meas_Z h hg N) V d
      have := prob_gff hV.1 d
      calc ev (fun V d k => (cst g V d k + Z g N V d k) ^ 2) V d
          ≤ ∫⁻ k, g V + (2 * Z g N V d k * g V + Z g N V d k ^ 2) ∂gffLaw V fun _ => d := lintegral_mono h1
        _ = g V + (2 * ev (Z g N) V d * g V + ev (fun V d k => Z g N V d k ^ 2) V d) := by
          rw [lintegral_add_left measurable_const, lintegral_add_left ((mZ.const_mul 2).mul_const _),
            lintegral_mul_const _ (mZ.const_mul 2), lintegral_const_mul _ mZ]
          simp [ev]
        _ ≤ g V + (2 * C * g V + (1 + 2 * C) * J V) := by
          gcongr
          · exact (Z_le h hg hJ hs N V hV d).trans (hC V hV)
          · exact Z_sq h hg hJ hg1 hC hs N V hV d
        _ = _ := by ring
    · unfold nxt
      rw [lintegral_const_mul]
      · exact mul_le_mul_right (hs U hU c) _
      · exact (hg.add hJ).comp ((measurable_cell0.comp (measurable_const.prodMk measurable_id)).comp (measurable_root h hU.1 c))

/-- Telescoping. -/
theorem tele (h : S43.U6_1a) {ψ w : Window → ℝ≥0∞} (hψ : Measurable ψ) (hw : Measurable w)
    (hs : ∀ V, Good V → ∀ d, ψ V + nxt w V d = w V) :
    ∀ N, ∀ U, Good U → ∀ c, ψ U + ev (fun V d k => Z ψ N V d k + At w (N + 1) V d k) U c = w U
  | 0, U, hU, c => by
    simp only [Z, At, zero_add]
    rw [show ev (fun V d k => stepF (cst w) V d k) U c = ev (stepF (cst w)) U c from rfl, step_cst h hU, hs U hU]
  | N + 1, U, hU, c => by
    have m1 := meas_add (meas_Z h hψ N) (meas_At h hw (N + 1))
    have m2 : MeasurableLocalFunction fun V d k => cst ψ V d k + (Z ψ N V d k + At w (N + 1) V d k) := meas_add (meas_cst hψ) m1
    have e : ev (fun V d k => Z ψ (N + 1) V d k + At w (N + 1 + 1) V d k) U c =
        ev (stepF fun V d k => cst ψ V d k + (Z ψ N V d k + At w (N + 1) V d k)) U c := by
      refine lintegral_congr_ae ?_
      filter_upwards [good_root h hU.1 hU.2 c] with k hk
      obtain ⟨n, -, h0, -⟩ := hk
      rw [Z, At, step_eq _ h0, step_eq _ h0, step_eq _ h0, add_assoc]
    have e2 : ∀ V, Good V → ∀ d, ev (fun V d k => cst ψ V d k + (Z ψ N V d k + At w (N + 1) V d k)) V d = w V := fun V hV d => by
      rw [ev_add hV d ψ]; exact tele h hψ hw hs N V hV d
    rw [e, le_antisymm (step_le h m2 hw (fun V hV d => (e2 V hV d).le) hU c) (step_ge h m2 hw (fun V hV d => (e2 V hV d).ge) hU c),
      hs U hU]

/-- Decay of a contracted function. -/
theorem At_le (h : S43.U6_1a) {w E : Window → ℝ≥0∞} (hw : Measurable w) (hE : Measurable E) {q : ℝ≥0∞}
    (hwE : ∀ V, Good V → w V ≤ E V) (hs : ∀ V, Good V → ∀ d, nxt E V d ≤ q * E V) :
    ∀ N, ∀ U, Good U → ∀ c, ev (At w N) U c ≤ q ^ N * E U
  | 0, U, hU, c => by rw [At, ev_cst hU, pow_zero, one_mul]; exact hwE U hU
  | N + 1, U, hU, c => by
    refine (step_le h (meas_At h hw N) (hE.const_mul (q ^ N)) (fun V hV d => At_le h hw hE hwE hs N V hV d) hU c).trans ?_
    unfold nxt
    rw [lintegral_const_mul]
    · rw [pow_succ, mul_assoc]; exact mul_le_mul_right (hs U hU c) _
    · exact hE.comp ((measurable_cell0.comp (measurable_const.prodMk measurable_id)).comp (measurable_root h hU.1 c))

end CriticalFK.P618
