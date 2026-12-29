import CriticalFK.P468BankClock

/-! Restricting a trunk bank to the closed base of a descendant pocket. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint MoT IGBlueprint.Lib
open scoped Classical
namespace CriticalFK.P468
open P25

def BankSegment (F : SphereMap) (s : Side) (W : Curve) : Prop :=
  ∃ a b u, 0 < a ∧ b < 1 ∧ RunsAlong F s W a b u ∧
    ∀ t ∈ Icc (0 : ℝ) 1, W.run t ∈ closure (F '' half) ↔ t ∈ Icc a b

theorem bank_pocket_step {F : SphereMap} (hf : Gd F) {W c : Curve} {p : Pocket}
    (hW : W.Simple) (hc : c.Simple ∧ halfChord c) (hp : p.ofChord c)
    (hf' : Gd (F ∘ p.chart)) (h0 : 0 < p.first) (h1 : p.last < 1)
    (hseg : BankSegment F p.side W) : BankSegment (F ∘ p.chart) p.side W := by
  obtain ⟨a, b, u, ha, hb, hu, ht⟩ := hseg
  obtain ⟨X, Y, hX, hXY, hfirst, hlast, hbase, hclosed⟩ := pocket_finite_base hc hp h0 h1
  have hY : 0 < Y := hX.trans hXY
  have hm := hu.2.2.2.2.1
  have him := hu.2.2.2.2.2.1
  have hEq := hu.2.2.2.2.2.2
  have hXa : u X ∈ Ioo a b := him ▸ mem_image_of_mem u hX
  have hYa : u Y ∈ Ioo a b := him ▸ mem_image_of_mem u hY
  have hlt : u X < u Y := hm hX hY hXY
  have hs0 : (F ∘ p.chart) (IGBlueprint.pt 0) = W.run (u X) := by
    change F (p.chart (IGBlueprint.pt 0)) = _
    rw [hp.2.2.2.2.1.1.2.1, hfirst]
    exact hEq X hX
  have hbank : bank (F ∘ p.chart) p.side = W.run '' Ioo (u X) (u Y) := by
    change (F ∘ p.chart) '' p.side.physicalRay = _
    rw [image_comp]
    change F '' p.base = _
    rw [hbase]
    exact (along_subinterval hu hX hXY).1
  obtain ⟨v, hv⟩ := S28C1.runs_along (gd_strip hf') hW (ha.trans hXa.1).le hlt
    (hYa.2.trans hb).le hs0.symm hbank
  refine ⟨u X, u Y, v, ha.trans hXa.1, hYa.2.trans hb, hv, ?_⟩
  have hdom : onSphere p.dom ⊆ half := fun z hz => (N6_6Region.dom_in hp hz).1
  have hclsub : closure (onSphere p.dom) ⊆ closure half := closure_mono hdom
  have hcl : closure ((F ∘ p.chart) '' half) = F '' closure (onSphere p.dom) := by
    rw [image_comp, N9_8.image_half hp, hf.closure_image (hdom.trans subset_closure)]
  have hbasecl : F '' closure p.base = W.run '' Icc (u X) (u Y) := by
    rw [hclosed]
    exact (along_subinterval hu hX hXY).2
  intro t ht0
  have hiff : W.run t ∈ closure ((F ∘ p.chart) '' half) ↔ W.run t ∈ F '' closure p.base := by
    rw [hcl]
    constructor
    · rintro ⟨z, hz, he⟩
      have htp : W.run t ∈ closure (F '' half) := by
        rw [hf.closure_image subset_closure]
        exact ⟨z, hclsub hz, he⟩
      have htb := (ht t ht0).1 htp
      have hbankclosed := along_closed_bank hf hu
      have htr : W.run t ∈ F '' closure p.side.physicalRay := by
        rw [hbankclosed]
        exact mem_image_of_mem _ htb
      obtain ⟨r, hr, hre⟩ := htr
      have hzr : z = r := hf.inj (hclsub hz)
        (closure_minimal ray_closure isClosed_closure hr) (he.trans hre.symm)
      refine ⟨z, ?_, he⟩
      rw [← pocket_shore_closure hc hp]
      exact ⟨hz, hzr ▸ hr⟩
    · exact fun hz => image_mono (closure_minimal (N6_6Region.base_closure hp) isClosed_closure) hz
  rw [hiff, hbasecl]
  constructor
  · rintro ⟨r, hr, he⟩
    have hr0 : r ∈ Icc (0 : ℝ) 1 :=
      ⟨(ha.trans hXa.1).le.trans hr.1, hr.2.trans (hYa.2.trans hb).le⟩
    exact hW hr0 ht0 he ▸ hr
  · exact mem_image_of_mem _

end CriticalFK.P468

#print axioms CriticalFK.P468.bank_pocket_step
