import CriticalFK.P492Tape
import CriticalFK.S48StatementsFinite

/-! The sectionwise measurability input suffices for arbitrary couplings:
finite depth reads a countable measurable code of the finite disk and tape. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P492
open S48

abbrev NearCode (d : ℕ) := Σ D : S08.Filling, TapeCode (dartCount D) d

def encodeNear (d : ℕ) (x : FDisk) : NearCode d :=
  ⟨x.1, readCode (dartCount x.1) d x.2⟩

theorem measurable_encodeNear (d : ℕ) : Measurable (encodeNear d) := by
  apply measurable_from_prod_countable_right
  intro D
  have hmk : Measurable (Sigma.mk (β := fun a : S08.Filling => TapeCode (dartCount a) d) D) := by
    apply measurable_iff_le_map.2
    exact iInf_le (fun a : S08.Filling =>
      MeasurableSpace.map (Sigma.mk (β := fun b : S08.Filling => TapeCode (dartCount b) d) a)
        (tapeCode_space (dartCount a) d)) D
  exact hmk.comp (measurable_readCode (dartCount D) d)

def decodeNear {d : ℕ} (c : NearCode d) : FDisk :=
  (c.1, if h : ∃ τ, readCode (dartCount c.1) d τ = c.2 then h.choose else fun _ _ => 0)

theorem near_decode {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω}
    (d : ℕ) (ε : ℝ) (x : FDisk) (ω : Ω) :
    Near T d ε (decodeNear (encodeNear d x)) ω ↔ Near T d ε x ω := by
  have hh : ∃ τ, readCode (dartCount x.1) d τ = readCode (dartCount x.1) d x.2 := ⟨x.2, rfl⟩
  apply near_code
  exact (show readCode (dartCount x.1) d
    (if h : ∃ τ, readCode (dartCount x.1) d τ = readCode (dartCount x.1) d x.2
      then h.choose else fun _ _ => 0) = readCode (dartCount x.1) d x.2 from by
        rw [dif_pos hh]; exact hh.choose_spec)

theorem near_event (hmeas : S48.NearMeasurable) {Ω W : Type} [MeasurableSpace Ω]
    [MeasurableSpace W] {T : TreeSpace Ω} (hT : IsDiskTree T)
    {Q : Measure W} {f : W → FDisk} {g : W → Ω} (hf : Measurable f) (hg : Measurable g)
    (hlaw : Q.map g = T.law) (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    NullMeasurableSet {z | Near T d ε (f z) (g z)} Q := by
  have he : {z | Near T d ε (f z) (g z)} =
      ⋃ c : NearCode d, {z | encodeNear d (f z) = c} ∩
        g ⁻¹' {ω | Near T d ε (decodeNear c) ω} := by
    ext z
    simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff, mem_preimage]
    constructor
    · intro h
      exact ⟨encodeNear d (f z), rfl, (near_decode d ε (f z) (g z)).2 h⟩
    · rintro ⟨c, hc, hn⟩
      subst c
      exact (near_decode d ε (f z) (g z)).1 hn
  rw [he]
  apply NullMeasurableSet.iUnion
  intro c
  refine ((measurable_encodeNear d |>.comp hf) (measurableSet_singleton c)).nullMeasurableSet.inter ?_
  exact (hmeas Ω T hT d ε hε (decodeNear c)).preimage
    ⟨hg, by rw [hlaw]⟩

#print axioms near_event
end CriticalFK.P492
