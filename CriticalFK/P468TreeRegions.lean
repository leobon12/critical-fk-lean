import CriticalFK.P468TreeInfinite

/-! Terminal regions do not depend on the minimum stopping depth. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P468
open P25 P25.Tr

theorem PrefixState.leaf_split {v : PrefixState} (hv : criticalPm.Leaf v.ty) :
    v.split true = Pm.triv (criticalPm.yl v.ty) := by
  cases v with
  | root =>
    have h := lm4_pos
    simp only [ty, Pm.Leaf, criticalPm] at hv
    rcases hv.2 with h' | h' <;> linarith
  | bead s e => cases s <;> cases e <;> simp [ty, beadType, Pm.Leaf] at hv
  | standard t => exact ite_eq_left hv

def padLeaf : ℕ → Nd → Nd
  | 0, ν => ν
  | n + 1, ν => (.left, 0) :: padLeaf n ν

theorem padLeaf_length (n : ℕ) (ν : Nd) : (padLeaf n ν).length = ν.length + n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [padLeaf, List.length_cons, ih, Nat.add_assoc]

theorem padLeaf_state {ν : Nd} (hν : criticalPm.Leaf (cutState ν).ty) (n : ℕ) :
    cutState (padLeaf n ν) = cutState ν := by
  induction n with
  | zero => rfl
  | succ n ih => rw [padLeaf, cutState, ih, PrefixState.leaf_next hν]

theorem padLeaf_ch {ν : Nd} (hν : criticalPm.Leaf (cutState ν).ty) (n : ℕ) (ω : Om) :
    cuttingTree.ch (padLeaf n ν) ω = cuttingTree.ch ν ω := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change cuttingTree.ch (padLeaf n ν) ω ∘ ((cutState (padLeaf n ν)).split true).kid _ _ = _
    rw [padLeaf_state hν, PrefixState.leaf_split hν]
    exact ih

theorem padLeaf_ex {ν : Nd} (hν : criticalPm.Leaf (cutState ν).ty) (n : ℕ) (ω : Om) :
    ω ∈ cuttingTree.ex (padLeaf n ν) ↔ ω ∈ cuttingTree.ex ν := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (ω ∈ cuttingTree.ex (padLeaf n ν) ∧
      ω (padLeaf n ν) ∈ ((cutState (padLeaf n ν)).split true).ok (.left, 0)) ↔ _
    rw [padLeaf_state hν, PrefixState.leaf_split hν]
    simpa [Pm.triv] using ih

theorem leaf_overlap {ν μ : Nd} {ω : Om} {z : ℂ}
    (hν : criticalPm.Leaf (cutState ν).ty) (hμ : criticalPm.Leaf (cutState μ).ty)
    (hz : cuttingTree.on z ν ω) (hz' : cuttingTree.on z μ ω) :
    cutState ν = cutState μ := by
  have he : padLeaf μ.length ν = padLeaf ν.length μ :=
    cuttingTree_ok.same_gen (z := z) (by simp only [padLeaf_length]; omega)
      ((padLeaf_ex hν _ ω).2 hz.1) ((padLeaf_ex hμ _ ω).2 hz'.1)
      (by rw [padLeaf_ch hν]; exact hz.2) (by rw [padLeaf_ch hμ]; exact hz'.2)
  rw [← padLeaf_state hν μ.length, he, padLeaf_state hμ]

theorem leaf_mem_rg (N : ℕ) {ν : Nd} {ω : Om} {z : ℂ}
    (hν : criticalPm.Leaf (cutState ν).ty) (hz : cuttingTree.on z ν ω) :
    z ∈ cuttingTree.rg (cuttingInterior N) ω := by
  have hh : cuttingTree.on z (padLeaf (N + 1) ν) ω :=
    ⟨(padLeaf_ex hν _ ω).2 hz.1, by rw [padLeaf_ch hν]; exact hz.2⟩
  rcases Typed.first cuttingTree_ok (A := cuttingInterior N) hh with ht | ⟨μ, hμ, hz⟩
  · refine mem_iUnion.2 ⟨padLeaf (N + 1) ν, mem_iUnion.2 ⟨⟨⟨ht, ?_⟩, hh.1⟩, hh.2⟩⟩
    intro hn
    apply hn
    refine ⟨?_, ?_⟩
    · rw [padLeaf_length]; omega
    · rwa [padLeaf_state hν]
  · exact mem_iUnion.2 ⟨μ, mem_iUnion.2 ⟨hμ, hz⟩⟩

theorem cutting_bd_leaf {N : ℕ} {ω : Om} {ν : Nd}
    (hν : cuttingTree.bd (cuttingInterior N) ω ν) :
    criticalPm.Leaf (cutState ν).ty := (not_not.1 hν.1.2).2

theorem cutting_leaf_vl {ν : Nd} (hν : criticalPm.Leaf (cutState ν).ty) :
    cuttingTree.vl ν = ((cutState ν).ty.x, (cutState ν).ty.x) := by
  rw [cuttingTree_vl]
  rcases e : (cutState ν).ty with ⟨k, x⟩
  rw [e] at hν
  obtain rfl : k = .P := hν.1
  rfl

theorem cutting_rg_eq (N M : ℕ) (ω : Om) :
    cuttingTree.rg (cuttingInterior N) ω = cuttingTree.rg (cuttingInterior M) ω := by
  have hh : ∀ N M, cuttingTree.rg (cuttingInterior N) ω ⊆ cuttingTree.rg (cuttingInterior M) ω := by
    intro N M z hz
    obtain ⟨ν, hν, hz⟩ := cuttingTree_ok.mem_cl hz
    rw [cl_eq hν] at hz
    exact leaf_mem_rg M (cutting_bd_leaf hν) ⟨hν.2, hz⟩
  exact Subset.antisymm (hh N M) (hh M N)

theorem cutting_vf_eq (N M : ℕ) (ω : Om) :
    cuttingTree.vf (cuttingInterior N) ω = cuttingTree.vf (cuttingInterior M) ω := by
  funext z
  by_cases hz : z ∈ cuttingTree.rg (cuttingInterior N) ω
  · obtain ⟨ν, hν, hzν⟩ := cuttingTree_ok.mem_cl hz
    rw [cutting_rg_eq N M] at hz
    obtain ⟨μ, hμ, hzμ⟩ := cuttingTree_ok.mem_cl hz
    rw [cuttingTree_ok.vf_eq hzν, cuttingTree_ok.vf_eq hzμ, cuttingTree_vl, cuttingTree_vl]
    rw [cl_eq hν] at hzν
    rw [cl_eq hμ] at hzμ
    rw [leaf_overlap (cutting_bd_leaf hν) (cutting_bd_leaf hμ) ⟨hν.2, hzν⟩ ⟨hμ.2, hzμ⟩]
  · have hh : ∀ k, z ∉ cuttingTree.rg (cuttingInterior k) ω := fun k => by rwa [cutting_rg_eq k N]
    have hc : ∀ k ν, z ∉ cuttingTree.cl (cuttingInterior k) ω ν := by
      intro k ν hν
      by_cases he : cuttingTree.bd (cuttingInterior k) ω ν
      · exact hh k (mem_iUnion.2 ⟨ν, mem_iUnion.2 ⟨he, by rwa [cl_eq he] at hν⟩⟩)
      · simpa only [cl, ite_eq_right he, mem_empty_iff_false] using hν
    rw [vf_zero (hc N), vf_zero (hc M)]

theorem cuttingTree_rgn (N : ℕ) :
    Rgn cuttingTree.P (2 * lm4) (2 * lm4)
      (cuttingTree.rg (cuttingInterior N)) (cuttingTree.vf (cuttingInterior N)) := by
  have h := cuttingTree_ok
  have hvl := fun {ω ν} (hν : cuttingTree.bd (cuttingInterior N) ω ν) => cutting_leaf_vl (cutting_bd_leaf hν)
  have hsum := fun ω Φ => h.sum_eq (A := cuttingInterior N) (ω := ω) (fun ν hν => by rw [hvl hν]) Φ
  refine ⟨h.rg_open _, h.rg_sub _, fun K hK => ?_, h.mvf _, ⟨2 * lm4, h.vf_le _⟩,
    fun ω z hz => ?_, h.vf_cont _, cuttingTree_full N, ?_, fun Φ => ?_, fun Φ => ?_⟩
  · exact meas_compact (F := cuttingTree.ch) (fun ν => h.gd ν) (fun ν => h.mch ν)
      (A := fun ν => {ω | cuttingTree.bd (cuttingInterior N) ω ν})
      (fun ν => (MeasurableSet.const _).inter (h.mex ν)) hK
  · obtain ⟨ν, hν, hz⟩ := h.mem_cl hz
    rw [h.vf_eq hz, hvl hν]
    exact (cutting_bd_leaf hν).2
  · have hpr := fun ν => (h ν).prob
    have h1 : ∀ᵐ ω ∂cuttingTree.P, ∀ ν, NI H ((cuttingTree.S ν).reg (ω ν)) := ae_all_iff.2 fun ν =>
      (measurePreserving_eval_infinitePi (fun ν => (cuttingTree.S ν).law) ν).quasiMeasurePreserving.ae (cuttingTree_ni ν)
    filter_upwards [cuttingTree_full N, h1] with ω h2 h3 using h.ni h2 h3
  · simp only [← hsum]
    exact Complex.measurable_exp.comp (Measurable.tsum fun ν => h.mterm Φ _ ν)
  · simp only [← hsum]
    rw [h.lim_id (cuttingTree_full N) Φ, exp_ee, V_id]
    congr 1
    funext z; exact two_same 0 _

end CriticalFK.P468

#print axioms CriticalFK.P468.cuttingTree_rgn
#print axioms CriticalFK.P468.cutting_rg_eq
