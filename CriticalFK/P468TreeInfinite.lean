import CriticalFK.P468StateEnds

/-! The infinite alternating tree, with standard completions in its disks. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P468
open P25

def cutState : Nd → PrefixState
  | [] => .root
  | i :: ν => PrefixState.next true (cutState ν) i.1

def cuttingTree : Tr := ⟨fun ν => (cutState ν).split true, (0, 0)⟩

theorem cutState_valid : ∀ ν, criticalPm.Vt (cutState ν).ty
  | [] => PrefixState.root_valid
  | i :: ν => PrefixState.next_valid _ _ i.1 (cutState_valid ν)

theorem cuttingTree_vl : ∀ ν, cuttingTree.vl ν = criticalPm.yl (cutState ν).ty
  | [] => rfl
  | i :: ν => PrefixState.split_lr _ _ i

theorem cuttingTree_ok : cuttingTree.Ok (2 * lm4) := fun ν => by
  rw [cuttingTree_vl]
  exact PrefixState.split_ok _ _ (cutState_valid ν)

theorem cuttingTree_ni (ν : Nd) :
    ∀ᵐ c ∂(cuttingTree.S ν).law, NI H ((cuttingTree.S ν).reg c) :=
  PrefixState.split_ni _ _ (cutState_valid ν)

theorem PrefixState.split_arg (v : PrefixState) {i : Ix} {c : Curve}
    (hc : c ∈ (v.split true).ok i) {w : ℂ} (hw : w ∈ H) :
    (i.1 = .left → w.arg ≤ (localCoord ((v.split true).kid i c) w).arg) ∧
      (i.1 = .right → (localCoord ((v.split true).kid i c) w).arg ≤ w.arg) := by
  cases v with
  | root => exact std_arg hc hw
  | bead s e => exact std_arg hc hw
  | standard t =>
    by_cases ht : criticalPm.Leaf t
    · simp only [split, Pm.St, ite_eq_left ht]
      exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
    · simp only [split, Pm.St, ite_eq_right ht] at hc ⊢
      exact std_arg hc hw

theorem cuttingTree_arg {z : ℂ} {i : Ix} {ν : Nd} {ω : Om}
    (hz : cuttingTree.on z (i :: ν) ω) :
    (i.1 = .left → (iv (cuttingTree.ch (i :: ν) ω) z).arg ≤ (iv (cuttingTree.ch ν ω) z).arg) ∧
      (i.1 = .right → (iv (cuttingTree.ch ν ω) z).arg ≤ (iv (cuttingTree.ch (i :: ν) ω) z).arg) := by
  have h1 := (cuttingTree_ok.on_cons.1 hz).2.1
  have h2 := cuttingTree_ok.iv_cons hz
  have h3 := (iv_mem hz.2).1
  rw [← h2]
  exact PrefixState.split_arg _ h1 h3

/-- Every point reaches a terminal disk, at any prescribed depth, almost surely. -/
theorem cuttingTree_reach (N : ℕ) {z : ℂ} (hz : z ∈ H) :
    ∀ᵐ ω ∂cuttingTree.P, ∃ ν : Nd, N < ν.length ∧ criticalPm.Leaf (cutState ν).ty ∧
      cuttingTree.on z ν ω := by
  have h := cuttingTree_ok
  filter_upwards [h.conv z, h.ae_on hz] with ω ⟨u, hu⟩ hon
  choose f hf hfz using hon
  have hstep : ∀ n, ∃ i : Ix, f (n + 1) = i :: f n := fun n => by
    rcases e : f (n + 1) with _ | ⟨i, κ⟩
    · have := hf (n + 1); rw [e] at this; simp at this
    · have h1 := hf (n + 1)
      have h2 := hfz (n + 1)
      rw [e] at h1 h2
      have h3 := (h.on_cons.1 h2).1
      exact ⟨i, by rw [h.same_gen (by rw [hf n]; simpa using h1) h3.1 (hfz n).1 h3.2 (hfz n).2]⟩
  choose i hi using hstep
  have hH : ∀ n, iv (cuttingTree.ch (f n) ω) z ∈ H := fun n => (iv_mem (hfz n).2).1
  have hpi := Real.pi_pos
  have hα : ∀ n, (iv (cuttingTree.ch (f n) ω) z).arg / Real.pi ∈ Ioo (0 : ℝ) 1 := fun n =>
    ⟨div_pos (arg_mem (hH n)).1 hpi, (div_lt_one hpi).2 (arg_mem (hH n)).2⟩
  have harg : ∀ n, ((i n).1 = .left →
      (iv (cuttingTree.ch (f (n + 1)) ω) z).arg / Real.pi ≤ (iv (cuttingTree.ch (f n) ω) z).arg / Real.pi) ∧
      ((i n).1 = .right → (iv (cuttingTree.ch (f n) ω) z).arg / Real.pi ≤
        (iv (cuttingTree.ch (f (n + 1)) ω) z).arg / Real.pi) := fun n => by
    have h1 := hfz (n + 1)
    rw [hi] at h1
    have h2 := cuttingTree_arg h1
    rw [← hi] at h2
    exact ⟨fun hs => div_le_div_of_nonneg_right (h2.1 hs) hpi.le,
      fun hs => div_le_div_of_nonneg_right (h2.2 hs) hpi.le⟩
  have hc : Tendsto (fun n => criticalPm.uv (cutState (f n)).ty
      ((iv (cuttingTree.ch (f n) ω) z).arg / Real.pi)) atTop (𝓝 u) := by
    refine hu.congr fun n => ?_
    have he := h.Un_eq (hfz n)
    rw [hf] at he
    rw [he]
    have he' : cuttingTree.va z (f n) ω = two (cuttingTree.vl (f n)).1 (cuttingTree.vl (f n)).2
        (iv (cuttingTree.ch (f n) ω) z) := ite_eq_left (hfz n)
    rw [he', cuttingTree_vl]
    unfold two Pm.uv
    ring
  obtain ⟨n, hn, hleaf⟩ := state_ends_after (v := fun n => cutState (f n))
    (s := fun n => (i n).1) (α := fun n => (iv (cuttingTree.ch (f n) ω) z).arg / Real.pi)
    (by rw [List.length_eq_zero_iff.1 (hf 0)]; rfl)
    (fun n => by rw [hi]; rfl) (fun n => cutState_valid (f n)) hα
    (fun n => (harg n).1) (fun n => (harg n).2) hc N
  exact ⟨f n, by rwa [hf], hleaf, hfz n⟩

def cuttingInterior (N : ℕ) : Set Nd :=
  {ν | ¬ (N < ν.length ∧ criticalPm.Leaf (cutState ν).ty)}

theorem cuttingInterior_depth (N : ℕ) : {ν : Nd | ν.length ≤ N} ⊆ cuttingInterior N :=
  fun _ hν hh => (not_lt_of_ge hν) hh.1

theorem cuttingTree_ae_rg (N : ℕ) {z : ℂ} (hz : z ∈ H) :
    ∀ᵐ ω ∂cuttingTree.P, z ∈ cuttingTree.rg (cuttingInterior N) ω := by
  filter_upwards [cuttingTree_reach N hz] with ω ⟨ν, h1, h2, h3⟩
  obtain ⟨κ, h4, h5⟩ : ∃ κ, cuttingTree.bd (cuttingInterior N) ω κ ∧
      z ∈ V (cuttingTree.ch κ ω) := by
    rcases Typed.first cuttingTree_ok (A := cuttingInterior N) h3 with h4 | h4
    · exact ⟨ν, ⟨⟨h4, fun hn => hn ⟨h1, h2⟩⟩, h3.1⟩, h3.2⟩
    · exact h4
  exact mem_iUnion.2 ⟨κ, mem_iUnion.2 ⟨h4, h5⟩⟩

theorem cuttingTree_full (N : ℕ) :
    ∀ᵐ ω ∂cuttingTree.P, volume (H \ cuttingTree.rg (cuttingInterior N) ω) = 0 := by
  have h := cuttingTree_ok
  have hP := h.prob
  have hm : MeasurableSet {q : Om × ℂ | q.2 ∈ H → q.2 ∈ cuttingTree.rg (cuttingInterior N) q.1} := by
    have e : {q : Om × ℂ | q.2 ∈ H → q.2 ∈ cuttingTree.rg (cuttingInterior N) q.1} =
        (Prod.snd ⁻¹' H)ᶜ ∪ {q : Om × ℂ | q.2 ∈ cuttingTree.rg (cuttingInterior N) q.1} := by
      ext q; simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage, imp_iff_not_or]
    rw [e]
    exact (measurable_snd QuantumZipper.isOpen_H.measurableSet).compl.union (h.meas_rg _)
  have h1 : ∀ᵐ z : ℂ, ∀ᵐ ω ∂cuttingTree.P, z ∈ H → z ∈ cuttingTree.rg (cuttingInterior N) ω :=
    ae_of_all _ fun z => by
      by_cases hz : z ∈ H
      · filter_upwards [cuttingTree_ae_rg N hz] with ω hω _ using hω
      · exact ae_of_all _ fun ω hz' => absurd hz' hz
  have h2 := (Measure.ae_ae_comm (μ := cuttingTree.P) (ν := (volume : Measure ℂ))
    (p := fun ω z => z ∈ H → z ∈ cuttingTree.rg (cuttingInterior N) ω) hm).2 h1
  filter_upwards [h2] with ω hω
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hω] with z hz hz' using hz'.2 (hz hz'.1)

end CriticalFK.P468

#print axioms CriticalFK.P468.cuttingTree_full
