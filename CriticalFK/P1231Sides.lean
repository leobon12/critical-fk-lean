import CriticalFK.P1231Tools
import CriticalFK.P1231Set
import CriticalFK.P1231Root
import CriticalFK.P955
import CriticalFK.P958Main
import CriticalFK.P804

/-! P1231: roots and tapes are drawn back from the records and from children which are read from common noise: one finite root, and the limit root. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical unitInterval
namespace CriticalFK.P1231
open S48 P658 P909

/-- The children of a root with the record `q`: the disk `j` reads the noise of its rank and its own uniform number. -/
def kids {N : Type} (H : ℕ × Window → N × I → FanInput) (w : Window) (q : Rich) (v : (ℕ → N) × (ℕ → I)) (j : ℕ) : FanInput :=
  H (ask w q.1 j) (v.1 (rk q.1 j), v.2 j)

theorem measurable_kids {N : Type} [MeasurableSpace N] {H : ℕ × Window → N × I → FanInput} (hH : ∀ c, Measurable (H c)) (w : Window) :
    Measurable (Function.uncurry (kids H w)) := by
  refine Measurable.of_eval fun j => ?_
  exact P564.measurable_varying (f := fun (p : Rich × ((ℕ → N) × (ℕ → I))) (b : Split) => H (ask w b j) (p.2.1 (rk b j), p.2.2 j))
    (fun b => (hH _).comp (by fun_prop)) measurable_fst.fst

/-- What `Linked` asks of the seeds. -/
def GoodTapes (w : Window) (v : FanInput × P842.Tapes) : Prop :=
  P842.GoodSeeds v.1.2 ∧ (∀ i, P842.GoodSeeds (P842.rawTapes w v i)) ∧ ∀ i, P657.DenseSeeds (P842.childTapes w v.1 (P842.rawTapes w v) i)

theorem finite_side (hF : FiniteBranch) {k : ℕ} {w : Window} (hk : Fit k w) {N : Type} [MeasurableSpace N] {μ : Measure N}
    [IsProbabilityMeasure μ] {H : ℕ × Window → N × I → FanInput} (hH : ∀ c, Measurable (H c))
    (hl : ∀ c, (μ.prod volume).map (H c) = fanLaw c.1) :
    ∃ F : FanInput × (((ℕ → N) × (ℕ → I)) × I) → FanInput × P842.Tapes, Measurable F ∧
      ((fanLaw k).prod (((Measure.infinitePi fun _ : ℕ => μ).prod (Measure.infinitePi fun _ : ℕ => (volume : Measure I))).prod
        (volume : Measure I))).map F = (fanLaw k).prod P842.tapesLaw ∧
      ∀ᵐ p ∂(fanLaw k).prod (((Measure.infinitePi fun _ : ℕ => μ).prod (Measure.infinitePi fun _ : ℕ => (volume : Measure I))).prod
        (volume : Measure I)), rich w (F p).1 = rich w p.1 ∧ (P842.output w (F p)).2 = kids H w (rich w p.1) p.2.1 ∧ GoodTapes w (F p) := by
  have hprob : ∀ m, IsProbabilityMeasure (fanLaw m) := fun _ => inferInstance
  obtain ⟨hr, ho, hlaw⟩ := hF k w hk
  set κ := (Measure.infinitePi fun _ : ℕ => μ).prod (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) with hκ
  let G : FanInput × P842.Tapes → Rich × (ℕ → FanInput) := fun v => (rich w v.1, (P842.output w v).2)
  have hG : Measurable G := (hr.comp measurable_fst).prodMk ho.snd
  have hC := measurable_kids hH w
  have hCq : ∀ q, Measurable (kids H w q) := fun q => hC.comp measurable_prodMk_left
  have hK : ∀ q, κ.map (kids H w q) = Measure.infinitePi fun j => fanLaw (sizeAt q.1 j) := fun q => by
    refine (children_law (fun j => hH (ask w q.1 j)) (rk_injective q.1)).trans ?_
    simp only [hl]; rfl
  let L : FanInput × ((ℕ → N) × (ℕ → I)) → Rich × (ℕ → FanInput) := fun p => (rich w p.1, kids H w (rich w p.1) p.2)
  have hL : Measurable L := (hr.comp measurable_fst).prodMk (hC.comp ((hr.comp measurable_fst).prodMk measurable_snd))
  have hLG : ((fanLaw k).prod κ).map L = ((fanLaw k).prod P842.tapesLaw).map G :=
    (read_law hr hC hK).trans hlaw.symm
  obtain ⟨g, hg, g1, g2⟩ := redraw (P := (fanLaw k).prod P842.tapesLaw) hG.aemeasurable
  have hA : MeasurePreserving (fun p : FanInput × (((ℕ → N) × (ℕ → I)) × I) => (L (p.1, p.2.1), p.2.2))
      ((fanLaw k).prod (κ.prod (volume : Measure I))) ((((fanLaw k).prod P842.tapesLaw).map G).prod (volume : Measure I)) :=
    ((⟨hL, hLG⟩ : MeasurePreserving L _ _).prod (MeasurePreserving.id (volume : Measure I))).comp
      (measurePreserving_prodAssoc (fanLaw k) κ (volume : Measure I)).symm
  have hB : MeasurePreserving (fun p : FanInput × (((ℕ → N) × (ℕ → I)) × I) => g (L (p.1, p.2.1), p.2.2))
      ((fanLaw k).prod (κ.prod (volume : Measure I))) ((fanLaw k).prod P842.tapesLaw) := (⟨hg, g1⟩ : MeasurePreserving g _ _).comp hA
  refine ⟨_, hB.measurable, hB.map_eq, ?_⟩
  -- the seeds
  have s0 : ∀ᵐ u ∂I01.seedsLaw, P842.GoodSeeds u := P958.Gap4_of
  have hraw := P955.Gap1_of P804.Gap7_of k hk.1 w hk.2
  have s1 : ∀ᵐ v ∂(fanLaw k).prod P842.tapesLaw, P842.GoodSeeds v.1.2 :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae s0)
  have s2 : ∀ᵐ v ∂(fanLaw k).prod P842.tapesLaw, ∀ i, P842.GoodSeeds (P842.rawTapes w v i) := by
    have ht := P842.tapes_good s0
    rw [← P842.raw_law hraw] at ht
    exact ae_of_ae_map hraw.2.1.aemeasurable ht
  obtain ⟨S, h3, h4, h5⟩ := exists_measurable_superset_of_null (ae_iff.1 s0)
  have s3 : ∀ᵐ p ∂(fanLaw k).prod κ, p ∈ {p | ∀ i, (kids H w (rich w p.1) p.2 i).2 ∉ S} := by
    refine (Measure.ae_prod_mem_iff_ae_ae_mem ?_).2 (.of_forall fun x => ?_)
    · exact forall_event fun i => (((measurable_pi_apply i).comp hL.snd).snd h4).compl
    · refine ae_all_iff.2 fun i => ?_
      have t1 : ∀ᵐ y ∂fanLaw (sizeAt (rich w x).1 i), y.2 ∉ S :=
        Measure.quasiMeasurePreserving_snd.ae (measure_eq_zero_iff_ae_notMem.1 h5)
      have t2 := (measurePreserving_eval_infinitePi (fun j => fanLaw (sizeAt (rich w x).1 j)) i).quasiMeasurePreserving.ae t1
      rw [← hK (rich w x)] at t2
      exact ae_of_ae_map (hCq _).aemeasurable t2
  have s4 : ∀ᵐ p ∂(fanLaw k).prod (κ.prod (volume : Measure I)), ∀ i, (kids H w (rich w p.1) p.2.1 i).2 ∉ S :=
    ((MeasurePreserving.id (fanLaw k)).prod (measurePreserving_fst (μ := κ) (ν := (volume : Measure I)))).quasiMeasurePreserving.ae s3
  filter_upwards [hA.quasiMeasurePreserving.ae g2, hB.quasiMeasurePreserving.ae s1, hB.quasiMeasurePreserving.ae s2, s4] with p a1 a2 a3 a4
  have a5 := congrArg Prod.fst a1
  have a6 := congrArg Prod.snd a1
  refine ⟨a5, a6, a2, a3, fun i => ?_⟩
  have a7 : P842.GoodSeeds (kids H w (rich w p.1) p.2.1 i).2 := by_contra fun h => a4 i (h3 h)
  have a8 : ((P842.output w (g (L (p.1, p.2.1), p.2.2))).2 i).2 = (kids H w (rich w p.1) p.2.1 i).2 := congrArg (fun c => (c i).2) a6
  rw [← a8] at a7
  exact a7.1

end CriticalFK.P1231
#print axioms CriticalFK.P1231.finite_side
