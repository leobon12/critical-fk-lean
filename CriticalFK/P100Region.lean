import CriticalFK.P100Side

/-! Cut regions: all points of a region give the same birth and the same region; regions of two
disks which differ by an automorphism correspond, and so do the sides. -/
noncomputable section
open Set Filter Topology MeasureTheory MoT
open IGBlueprint hiding H
open scoped ENNReal NNReal
namespace CriticalFK.P100
open CriticalFK.S05
open QuantumZipper (H fwdMap fwdMapInv fwdHull)
open S04 (DiskAut autMap)
open P106 (d0 Gen dom drv)

/-- The point `q` lies in a cut region. -/
def Cuts (d : MarkedD) (g : Geometry) (q : ℂ) : Prop :=
  q ∈ IGBlueprint.D ∧ birthTime d g q < ⊤ ∧ q ∈ bornRegion d g q ∧
    bornRegion d g q ≠ targetComponent d g (birthTime d g q).toNNReal

variable {γ : ℝ} {A : DiskAut} {c : ℝ≥0} {d d' : MarkedD} {g g' : Geometry} {q p : ℂ}

theorem Cuts.comp (h : Cuts d g q) :
    IsComp (IGBlueprint.D \ parentTrace d g '' Icc 0 (birthTime d g q).toNNReal) (bornRegion d g q) :=
  ⟨q, connectedComponentIn_subset _ _ h.2.2.1, rfl⟩

theorem Cuts.sub (h : Cuts d g q) : bornRegion d g q ⊆ IGBlueprint.D :=
  (connectedComponentIn_subset _ _).trans sdiff_subset

theorem Cuts.early (h : Cuts d g q) (hd : P112.Marks d) (hg : Fair g) {u : ℝ≥0}
    (hu : u < (birthTime d g q).toNNReal) : bornRegion d g q ⊆ targetComponent d g u := by
  have hq : q ∈ targetComponent d g u := by
    by_contra hn
    have h1 : birthTime d g q ≤ u := iInf_le (fun s : {s : ℝ≥0 // q ∉ targetComponent d g s} => (s.val : ℝ≥0∞)) ⟨u, hn⟩
    exact absurd (ENNReal.toNNReal_mono ENNReal.coe_ne_top h1) (not_le.2 (by simpa using hu))
  obtain ⟨⟨z, hz, e⟩, -⟩ := P112.target_spec hd hg.1 u
  rw [e] at hq ⊢
  rw [connectedComponentIn_eq hq]
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn h.2.2.1 ((connectedComponentIn_subset _ _).trans ?_)
  exact sdiff_subset_sdiff_right (image_mono (Icc_subset_Icc_right hu.le))

theorem Cuts.birth_eq (h : Cuts d g q) (hd : P112.Marks d) (hg : Fair g) (hp : p ∈ bornRegion d g q) :
    birthTime d g p = birthTime d g q := by
  set σ := (birthTime d g q).toNNReal with hσ
  have e : birthTime d g q = σ := (ENNReal.coe_toNNReal h.2.1.ne).symm
  rw [e]
  refine le_antisymm (iInf_le_of_le ⟨σ, fun hT => ?_⟩ le_rfl) (le_iInf fun s => ?_)
  · exact h.2.2.2 (P112.comp_eq h.comp (P112.target_spec hd hg.1 σ).1 hp hT)
  · by_contra hn
    exact s.2 (h.early hd hg (ENNReal.coe_lt_coe.1 (not_le.1 hn)) hp)

theorem Cuts.region_eq (h : Cuts d g q) (hd : P112.Marks d) (hg : Fair g) (hp : p ∈ bornRegion d g q) :
    bornRegion d g p = bornRegion d g q := by
  have h1 := h.birth_eq hd hg hp
  unfold bornRegion at hp ⊢
  rw [h1]; exact (connectedComponentIn_eq hp).symm

theorem Cuts.of_mem (h : Cuts d g q) (hd : P112.Marks d) (hg : Fair g) (hp : p ∈ bornRegion d g q) : Cuts d g p := by
  refine ⟨h.sub hp, ?_, ?_, ?_⟩
  · rw [h.birth_eq hd hg hp]; exact h.2.1
  · rw [h.region_eq hd hg hp]; exact hp
  · rw [h.region_eq hd hg hp, h.birth_eq hd hg hp]; exact h.2.2.2

theorem region_sub (d : MarkedD) (g : Geometry) (q : ℂ) : bornRegion d g q ⊆ IGBlueprint.D :=
  (connectedComponentIn_subset _ _).trans sdiff_subset

/-! ## Correspondence -/

theorem aut_image_inj (A : DiskAut) {S T : Set ℂ} (hS : S ⊆ IGBlueprint.D) (hT : T ⊆ IGBlueprint.D)
    (h : autMap A '' S = autMap A '' T) : S = T := by
  ext z
  constructor
  · intro hz; exact (mem_aut hT (hS hz)).1 (h ▸ mem_image_of_mem _ hz)
  · intro hz; exact (mem_aut hS (hT hz)).1 (h ▸ mem_image_of_mem _ hz)

theorem Cov.cuts (k : Cov γ A c d d') (s : Scaled c g g') (h : Fair g) (hq : q ∈ IGBlueprint.D) :
    Cuts d g (autMap A q) ↔ Cuts d' g' q := by
  have hc : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 s.pos.ne'
  have eb := k.birth s h hq
  have er := k.region s h hq
  have et := k.target s h (birthTime d' g' q).toNNReal
  have e1 : (birthTime d g (autMap A q)).toNNReal = c * (birthTime d' g' q).toNNReal := by
    rw [eb, ENNReal.toNNReal_mul, ENNReal.toNNReal_coe]
  unfold Cuts
  rw [e1, er, ← et, eb, mem_aut (region_sub d' g' q) hq]
  refine and_congr (iff_of_true (aut_ball A hq) hq) (and_congr ?_ (and_congr_right fun _ => not_congr ⟨?_, fun e => by rw [e]⟩))
  · constructor
    · intro h1; by_contra h2
      rw [top_le_iff.1 (not_lt.1 h2), ENNReal.mul_top hc] at h1; exact lt_irrefl _ h1
    · exact fun h1 => ENNReal.mul_lt_top ENNReal.coe_lt_top h1
  · exact aut_image_inj A (region_sub d' g' q) (target_sub d' g' k.marks' (s.fair h) _)

end CriticalFK.P100
#print axioms CriticalFK.P100.Cov.cuts
