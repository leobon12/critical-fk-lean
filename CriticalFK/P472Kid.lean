import CriticalFK.P472Mixed
import CriticalFK.P472Own

/-! P472, part 17: the cut disks of a good sample have good boundary measures. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P472
open CriticalFK.S05 S44 S07
open P114 (Same kf stq)
open P112 (Marks)
open P104 (LM)
open P106 (Gen)
open S04 (CircleLength)
open MoT.Anc6 (ofStrip)

variable {h : HField} {g : Geometry} {d : S05.MarkedD}

/-- What is known of the disk of a cut. -/
structure Child4 (x : PinchDisk S05.D) : Prop where
  good : Good4 (kc x)
  len : (x.disk.1.2.2 : Measure ℂ) = LM 2 (kc x)
  per : 0 < x.perimeter
  circle : CircleLength (x.disk.1.2.2 : Measure ℂ) x.perimeter

theorem child_of {x : PinchDisk S05.D} (hm : kc x ∈ GS) (he : (x.disk.1.2.2 : Measure ℂ) = (S04.finiteVersion (LM 2 (kc x)) : Measure ℂ))
    (hp : x.perimeter = ((x.disk.1.2.2 : Measure ℂ) univ).toReal) (h0 : 0 < x.perimeter) : Child4 x := by
  have hfin : IsFiniteMeasure (LM 2 (kc x)) := by
    by_contra k
    have k1 : S04.finiteVersion (LM 2 (kc x)) = 0 := dite_eq_right k
    rw [he, k1] at hp
    rw [hp] at h0; simp at h0
  have e : (x.disk.1.2.2 : Measure ℂ) = LM 2 (kc x) := by rw [he, P91.finiteVersion_coe]
  have hG : Good4 (kc x) := (GS_surf hm).good fun k => by
    rw [hp, e] at h0
    unfold LM at h0
    rw [half_eq, k, smul_zero, Measure.map_zero] at h0
    simp at h0
  obtain ⟨l, hl, h1⟩ := hG.len
  have h2 := good_circle hG.atom h1
  have e2 : x.perimeter = l := by rw [hp, e, h2.2.1, ENNReal.toReal_ofReal hl.le]
  exact ⟨hG, e, h0, by rw [e, e2]; exact h2⟩

theorem recd_disk (γ : ℝ) (d : S05.MarkedD) (g : Geometry) (q : ℂ) :
    (P100.recd γ d g q).disk.1 = pulledDisk γ d.1.1 (componentChart (bornRegion d g q)) := by
  unfold P100.recd; dsimp only

theorem recd_per (γ : ℝ) (d : S05.MarkedD) (g : Geometry) (q : ℂ) :
    (P100.recd γ d g q).perimeter = (((pulledDisk γ d.1.1 (componentChart (bornRegion d g q))).2.2 : Measure ℂ) univ).toReal := by
  unfold P100.recd; dsimp only; rfl

theorem state_len (k : S04.StripField) :
    ((S04.diskState 2 k).2.2 : Measure ℂ) = (S04.finiteVersion (LM 2 (ofStrip 2 (S04.diskState 2 k).1)) : Measure ℂ) := by
  rw [P91.lengthState_eq]
  have : (S04.diskState 2 k).1 = k := rfl
  rw [this]; rfl

theorem raw_len {n : ℕ} {x : PinchDisk S05.D} (hx : rawCut 2 d g n = some x) :
    (x.disk.1.2.2 : Measure ℂ) = (S04.finiteVersion (LM 2 (kc x)) : Measure ℂ) := by
  obtain ⟨-, -, e⟩ := P100.raw_iff.1 hx
  unfold kc
  rw [e, recd_disk]
  exact state_len _

theorem raw_per {n : ℕ} {x : PinchDisk S05.D} (hx : rawCut 2 d g n = some x) :
    x.perimeter = ((x.disk.1.2.2 : Measure ℂ) univ).toReal := by
  obtain ⟨-, -, e⟩ := P100.raw_iff.1 hx
  rw [e, recd_disk, recd_per]

theorem Smp.per_pos (S : Smp h d g) {n : ℕ} {x : PinchDisk S05.D} (hx : rawCut 2 d g n = some x) : 0 < x.perimeter := by
  have hoff : (cutReadout 2 (d, g)).exploration.offspring n = some (pinchChild 2 d g x) := by
    show (rawCut 2 d g n).map _ = _; rw [hx]; rfl
  obtain ⟨a, -, ha, hp, -⟩ := S.matched.1 n _ hoff
  have e : (pinchChild 2 d g x).perimeter = x.perimeter := rfl
  rw [← e, hp]; exact abs_pos.2 ha.2.2

theorem Smp.child (S : Smp h d g) (hF : ∀ n x, rawCut 2 d g n = some x → kc x ∈ GS) {n : ℕ} {x : PinchDisk S05.D} (hx : rawCut 2 d g n = some x) :
    Child4 x := child_of (hF n x hx) (raw_len hx) (raw_per hx) (S.per_pos hx)

end CriticalFK.P472
