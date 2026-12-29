import CriticalFK.P731LateRim
import CriticalFK.P731Birth
import CriticalFK.P468Plan

/-! The physical closing point of an odd-level disk is its infinity mark. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT IGBlueprint.Lib
open scoped ENNReal NNReal Classical
namespace CriticalFK.P731
open P25 S44 P468

theorem clock_lt {u v : ℝ≥0} : (u : ℝ) / (1 + u) < (v : ℝ) / (1 + v) ↔ u < v := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity), ← NNReal.coe_lt_coe]
  constructor <;> intro h <;> nlinarith

theorem clock_mem (u : ℝ≥0) : (u : ℝ) / (1 + u) ∈ Ico (0 : ℝ) 1 := by
  have h : (0 : ℝ) < 1 + u := by positivity
  exact ⟨by positivity, (div_lt_one h).2 (by linarith)⟩

theorem clock_onto {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) : ∃ u : ℝ≥0, (u : ℝ) / (1 + u) = t := by
  refine ⟨⟨t / (1 - t), div_nonneg h0 (sub_pos.2 h1).le⟩, ?_⟩
  change (t / (1 - t)) / (1 + t / (1 - t)) = t
  have hne : 1 - t ≠ 0 := ne_of_gt (sub_pos.2 h1)
  field_simp
  <;> ring

theorem free_birth_mark {d : S05.MarkedD} {ω : Om} {ψ : HField} {g : S05.Geometry}
    (hd : P112.Marks d) (hgen : P106.Gen g) (hm : LoopMatch ω ψ) (hg : TreeGeometry ω)
    (hp : TreePockets ω) (hG : IsTour ψ g) (hdis : DisjointRings ψ)
    {s : Side} {σ : List ℕ} {k : ℕ} (hσ : σ ≠ []) (hodd : ¬ Even σ.length)
    (ho : ω ∈ cuttingTree.ex ((s, k) :: beadAddress s σ)) {S : ℝ≥0}
    (B : P212.Born d g (P114.Ma d '' V (cuttingTree.ch ((s, k) :: beadAddress s σ) ω)) S) :
    IGBlueprint.pt (g.full S) = cuttingTree.ch ((s, k) :: beadAddress s σ) ω pole := by
  obtain ⟨a, b, r, ha, hb, hu, ht⟩ := bead_bank_segment hg s hσ ho.1
  have hab := hu.2.1
  have hgood : N4_5I.Good (line ψ) := hm.1.symm ▸ (hp .left []).1
  have hrun : ∀ v : ℝ≥0, IGBlueprint.pt (trunkAt ψ v) = (ω []).run ((v : ℝ) / (1 + v)) := fun v => by
    rw [trunkAt_pt hgood, hm.1]
  have hinj : InjOn (ω []).run (Icc 0 1) := (hg s []).simple
  have htime : ∀ {v : ℝ≥0} {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
      (ω []).run t = IGBlueprint.pt (trunkAt ψ v) → t = (v : ℝ) / (1 + v) := fun {v t} h0 h =>
    hinj h0 (Ico_subset_Icc_self (clock_mem v)) (h.trans (hrun v))
  obtain ⟨u, hub⟩ := clock_onto (ha.trans hab).le hb
  have hgd := cuttingTree_ok.gd ((s, k) :: beadAddress s σ) ω
  have hpt : g.full S = trunkAt ψ u := by
    refine born_point hd hgen hG hdis hgd.V_sub hgd.V_open (old_disk_bounded hσ hg ho) B ?_ ?_
    · intro z hz hzH
      rcases rim_before hm hg hp hσ hodd ho hab ha.le hb.le ht hzH ((pt_frontier_cs _ _).2 hz) with
        ⟨t, ht0, hte⟩ | ⟨n, hn, hzn, a', ha0, hlt, hc⟩
      · left
        obtain ⟨v, hv⟩ := clock_onto (ha.le.trans ht0.1) (ht0.2.trans_lt hb)
        refine ⟨v, ?_, OnePoint.coe_injective ((hrun v).trans (hv ▸ hte))⟩
        by_contra hlt
        have h := clock_lt.2 (not_le.1 hlt)
        rw [hub, hv] at h
        exact h.not_ge ht0.2
      · refine Or.inr ⟨n, hn, hzn, clock_lt.1 ?_⟩
        rw [hub, ← htime ha0 hc]
        exact hlt
    · intro v hv
      have hv' : (v : ℝ) / (1 + v) < b := hub ▸ clock_lt.2 hv
      obtain ⟨n, z, hn, hzn, hzH, hzf, a', ha0, hlt, hc⟩ :=
        rim_late hm hg hp hσ hodd ho hu hv'
      refine ⟨n, z, hn, hzn, (pt_frontier_cs _ _).1 hzf, hzH, clock_lt.1 ?_⟩
      rw [← htime ⟨ha.le.trans ha0.1.le, ha0.2.le.trans hb.le⟩ hc]
      exact hlt
  rw [hpt, hrun, hub, (old_disk_marks hσ hg ho).2]
  exact (along_marks (cuttingTree_ok.gd _ _) hu).2.symm

theorem Gap5_of : CriticalFK.P468.Gap5 := by
  intro d x g ω h T N s σ v hv hodd j ch hj he
  obtain ⟨τ, k, hm⟩ := cell_match_forward (N s) T.loops.1 T.lines T.pockets hv
  obtain ⟨a, ha, hh⟩ := hm.chart
  have hr : v.region = V (cuttingTree.ch ((s, k) :: beadAddress s τ) ω) := hh.region ha
  obtain ⟨B, -⟩ := raw_born h.marks h.gen hj
  rw [he, hr] at B
  have hp := free_birth_mark h.marks h.gen T.loops T.geometry T.pockets h.tour h.disjoint
    hm.nonempty (hm.length ▸ hodd) hm.occupied B
  have hz : v.chart pole = cuttingTree.ch ((s, k) :: beadAddress s τ) ω pole := by
    simpa only [Function.comp_apply, MoT.S16RB.mul_pole] using
      hh (frontier_subset_closure S26B.ends_frontier.2)
  have hroot : ch.root = S05.parentTrace d g (S05.birthTime d g (S05.rationalPoint j)).toNNReal := by
    obtain ⟨-, -, rfl⟩ := P100.raw_iff.1 hj
    rfl
  change pt ch.root = S05.parentChart d (v.chart pole)
  rw [hroot, P114.ma_trace h.marks h.gen.tame, hz, ← hp]
  exact (P100.parent_pt h.marks (h.gen.tame.2 _)).symm

end CriticalFK.P731
#print axioms CriticalFK.P731.Gap5_of
