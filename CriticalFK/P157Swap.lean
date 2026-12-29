import CriticalFK.P157Base
import CriticalFK.P157Couple
import CriticalFK.P146Proxy

/-! P157: the bound of the images of the boundary goes over to a disk of the same class. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal
namespace CriticalFK.P157
open S04 S06

/-- Two locally free fields which differ by a random automorphism. -/
theorem move_ae {R : Type} [MeasurableSpace R] {P : Measure R} [IsProbabilityMeasure P] {d y : R → S05.D}
    (md : Measurable d) (my : Measurable y) (Ld : LocGFF dWin (P.map fun q => S05.unitField 2 (d q).1))
    (Ly : LocGFF dWin (P.map fun q => S05.unitField 2 (y q).1)) (hy : ∀ᵐ q ∂P, P107.Ok (y q))
    (h : ∀ᵐ q ∂P, P107.root 2 (d q) = P107.root 2 (y q)) :
    ∀ᵐ q ∂P, ∀ T, ImageBound 2 (y q).1.1 boundaryCircle T → ImageBound 2 (d q).1.1 boundaryCircle T := by
  have mu : Measurable fun x : S05.D => S05.unitField 2 x.1 := (measurable_chg 2 P132.conf_lg).comp measurable_fst.fst
  have mmy : Measurable fun q => S05.unitField 2 (y q).1 := mu.comp my
  have qs : Measure.QuasiMeasurePreserving Prod.snd ((Measure.dirac ()).prod P) P := Measure.quasiMeasurePreserving_snd
  have hs : ((Measure.dirac ()).prod P).map Prod.snd = P := by rw [Measure.map_snd_prod, measure_univ, one_smul]
  have key := P146.proxy_pullback (Measure.dirac ()) P dWin dWin 2 (fun q => S05.unitField 2 (d q).1)
    (fun _ _ => id) (fun _ q => mv (d q.2, y q.2)) (fun _ q => S05.unitField 2 (y q.2).1)
    (mu.comp md) Ld (fun _ _ => ⟨differentiableOn_id, injOn_id _, mapsTo_id _⟩)
    (fun _ => Eventually.of_forall fun q => mv_onto _)
    (fun _ => ⟨(mu.comp my).comp measurable_snd, by
      have e : ((Measure.dirac ()).prod P).map (fun q => S05.unitField 2 (y q.2).1) = P.map fun q => S05.unitField 2 (y q).1 := by
        conv_rhs => rw [← hs]
        rw [Measure.map_map mmy measurable_snd]; rfl
      rw [e]; exact Ly⟩)
    (fun _ => by
      filter_upwards [qs.ae hy, qs.ae h] with q h1 h2
      exact mv_field (root_bad h1 h2) h1 h2)
    (fun _ z => measurable_const)
    (fun _ z => (measurable_mv z).comp ((md.prodMk my).comp measurable_snd))
  have key2 : ∀ᵐ q ∂P, ∀ p : InteriorPath (points dWin),
      length (unitProxy 2 (d q).1.1) (mv (d q, y q) ∘ p.1) 0 1 =
        weightedLength (unitProxy 2 (y q).1.1) (fun z => ENNReal.ofReal (‖deriv (mv (d q, y q)) z‖ ^ chargeWeight 2)) p.1 := by
    have k := Measure.ae_ae_of_ae_prod key
    rw [ae_dirac_eq] at k
    filter_upwards [show ∀ᵐ q ∂P, _ from k] with q hq p
    exact hq 0 p
  filter_upwards [key2] with q hq T hT
  exact image_move (mv_onto _).conf (mv_cont _) (mv_closed _) (mv_circle _) hq hT

end CriticalFK.P157
