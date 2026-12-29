import CriticalFK.P1090Decode
import CriticalFK.P1025Plan
import CriticalFK.P1113

/-! P1090: assembly. Pole avoidance follows from the side trees; the regularity of all layers is moved
from the side kernels to the samples; the wall windows give one common conull set of samples. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1090
open S10 P801

/-- A wall with a tree on a side has another wall there. -/
theorem second_wall {h : PlaneField} {S : WallSystem} {W : S10.Wall} {s : Side} {D : JordanHierarchy}
    (hv : ∀ V, Occurs S V → V.Valid) (hW : Occurs S W) (hD : SideTree h S W s D) :
    ∃ V, Occurs S V ∧ V.loop ≠ W.loop := by
  obtain ⟨B, hB, -⟩ := P209.side_twoSides (hv W hW) s
  obtain ⟨x, hx⟩ := hB.connA.nonempty
  have h1 := D.dense_children [] D.root_active (hD.1 ▸ hx)
  obtain ⟨y, -, hy⟩ := mem_closure_iff.1 h1 univ isOpen_univ trivial
  simp only [mem_iUnion] at hy
  obtain ⟨i, hi, -⟩ := hy
  obtain ⟨V, t, hV, he, -⟩ := hD.2.2.1 [i] (by simp) hi
  refine ⟨V, hV, fun hl => ?_⟩
  obtain ⟨C, hC, -⟩ := P209.side_twoSides (hv V hV) t
  have h2 : V.loop.trace ⊆ W.side s :=
    hC.clA.trans (he ▸ (D.tree.child_closure i [] hi).trans hD.1.subset)
  obtain ⟨z, hz⟩ := (P202.trace_connected (hv V hV)).nonempty
  exact (P202.side_disj (hv W hW) s).le_bot ⟨h2 hz, hl ▸ hz⟩

/-- The event that all layers of a side tree are regular. -/
def sideFine (s : Side) : Set (S10.Wall × PlaneField) :=
  {q | TreeFine (sideWindow q.1 s) (q.1.datum s) (restrictField (sideWindow q.1 s) q.2)}

theorem measurable_sideFine (hF : TwoValuedFamilySpec twoValuedFamily) (s : Side) :
    MeasurableSet (sideFine s) := by
  let f : S10.Wall × PlaneField → Window × ℝ × PlaneField := fun q => (sideWindow q.1 s, q.1.datum s, q.2)
  have h1 : Measurable f :=
    ((P206.measurable_sideWindow s).comp measurable_fst).prodMk
      (((P202.measurable_datum s).comp measurable_fst).prodMk measurable_snd)
  have h2 := h1 (measurable_treeFine hF ⊤)
  have e : sideFine s = f ⁻¹' {p : Window × ℝ × PlaneField |
      p.1 ≤ ⊤ ∧ TreeFine p.1 p.2.1 (restrictField p.1 p.2.2)} :=
    Set.ext fun q => (and_iff_right (le_top : sideWindow q.1 s ≤ ⊤)).symm
  rw [e]; exact h2

section
variable (hF : S43.U6_1a) {p : Bool} {Q : Measure WallSample} (hQ : PreliminaryCoupling p Q)
  {L : PalmSample → PlaneField} (hm : Measurable L)
  (he : ∀ᵐ x ∂wallCampbell Q, L x = liftAtWall x.1.1 x.2)
  (hT : ∀ᵐ x ∂wallCampbell Q, ∀ s, ∃ D : JordanHierarchy, SideTree (L x) x.1.2 x.2 s D ∧
    RealizesHierarchy (diskHierarchy (sideWindow x.2 s) (x.2.datum s)
      (restrictField (sideWindow x.2 s) (L x))) D)
include hF hQ hm he hT

theorem ae_no_pole : ∀ᵐ x ∂wallCampbell Q, pole ∉ x.2.loop.trace := by
  refine P1075.no_pole_of_neighbour hQ ?_ (P1113.Gap2_of hF p Q hQ L hm he (P1112.Gap1_of p Q hQ L hm he))
  filter_upwards [hQ.2.2.1, P1013.ae_wallCampbell_iff.1 hT] with y hv hy W hW _
  obtain ⟨D, hD, -⟩ := hy W hW .left
  exact second_wall (fun V hV => (hv.1.1 V hV).1) hW hD

/-- At almost every counted wall all layers of both side trees are regular. -/
theorem ae_side_fine (s : Side) : ∀ᵐ x ∂wallCampbell Q, (x.2, L x) ∈ sideFine s := by
  have h2 := P1113.side_transfer hQ hm he (P1112.Gap1_of p Q hQ L hm he) s
    (measurable_sideFine hF.1 s) fun W hW hp μ hμ hμs => by
    have h3 := ae_treeFine hF.1 (P202.side_dirichlet hW hp s) (W.datum s)
    rw [← hμs] at h3
    exact ae_of_ae_map (Lib.N2_3R.measurable_restrictField le_top).aemeasurable h3
  filter_upwards [h2, ae_no_pole hF hQ hm he hT, he] with x hx hp hl
  rw [hl]; exact hx hp

/-- Bounded means, and vanishing variance for every test. -/
theorem ae_layers (s : Side) : ∀ᵐ x ∂wallCampbell Q,
    (∀ n z, |layerMean (sideWindow x.2 s) (lay L s n x) z| ≤ P203.generationBound (x.2.datum s) n) ∧
      ∀ φ : PlaneTest, Tendsto (fun n => varAt φ s (x.2, lay L s n x)) atTop (𝓝 0) := by
  filter_upwards [ae_side_fine hF hQ hm he hT s, hT] with x hx hD
  obtain ⟨D, -, hr⟩ := hD s
  have hx' : TreeFine (sideWindow x.2 s) (x.2.datum s) (restrictField (sideWindow x.2 s) (L x)) := hx
  have ho := onTree hx' hr
  exact ⟨mean_le ho (hr.2.2 [] D.root_active), fun φ => variance_tendsto ho φ⟩

theorem exists_good (hfresh : PalmFresh Q L) : ∃ ns : S10.Wall → Side → Finset (ℕ × ℕ) × (ℕ × ℕ) → ℕ → ℕ,
    ∀ᵐ x ∂wallCampbell Q, ∀ s, SideGood ns (L x) x.2 s := by
  let : SigmaFinite ((wallCampbell Q).map Prod.snd) := hQ.2.2.2.2.2.2.2.2.2
  let ν := (wallCampbell Q).map Prod.snd
  let E : ℕ → Set S10.Wall := spanningSets ν
  have hE : ∀ k, MeasurableSet (E k) := measurableSet_spanningSets ν
  have hfin : ∀ k, wallCampbell Q (Prod.snd ⁻¹' E k) < ∞ := fun k => by
    rw [← Measure.map_apply measurable_snd (hE k)]
    exact measure_spanningSets_lt_top ν k
  have hv := P1013.ae_counted_valid hQ
  have hconv := fun (k : ℕ) (s : Side) (q : Finset (ℕ × ℕ) × (ℕ × ℕ)) =>
    (means_tendsto hF hm hfresh hv s (P1112.core q)
      ((ae_layers hF hQ hm he hT s).mono fun x hx => hx.2 _) (hE k) (hfin k)).exists_seq_tendsto_ae
  choose ms _ hms using hconv
  refine ⟨fun W s q => ms (spanningSetsIndex ν W) s q, ?_⟩
  have h1 : ∀ᵐ x ∂wallCampbell Q, ∀ (s : Side) (k : ℕ) (q : Finset (ℕ × ℕ) × (ℕ × ℕ)),
      x.2 ∈ carry (E k) (P1112.core q) s → Tendsto (fun i => L x (P1112.core q) -
        meanAt (P1112.core q) s (x.2, lay L s (ms k s q i) x)) atTop (𝓝 0) := by
    refine ae_all_iff.2 fun s => ae_all_iff.2 fun k => ae_all_iff.2 fun q => ?_
    exact (ae_restrict_iff' (measurable_snd (measurable_carry (hE k) _ s))).1 (hms k s q)
  filter_upwards [h1, ae_all_iff.2 fun s => ae_layers hF hQ hm he hT s] with x hx hb s
  refine ⟨(hb s).1, fun q hq => ?_⟩
  have h2 := hx s (spanningSetsIndex ν x.2) q ⟨mem_spanningSetsIndex ν x.2, hq⟩
  have h3 := (tendsto_const_nhds (x := L x (P1112.core q))).sub h2
  simp only [sub_sub_cancel, sub_zero] at h3
  exact h3
end

/-- **P1025.Gap2**: on one common conull set of samples the tables of generation means of both sides
of every occupied wall are decoded by deterministic maps. -/
theorem Gap2_of : CriticalFK.P1025.Gap2 := by
  intro hF _ _ p Q hQ hG
  obtain ⟨-, L, hm, he, hT, hfresh⟩ := hG
  obtain ⟨ns, hns⟩ := exists_good hF hQ hm he hT hfresh
  refine ⟨_, ?_, decodable_of_good (ns := ns)⟩
  have h1 : ∀ᵐ x ∂wallCampbell Q, ∀ s, SideGood ns (liftAtWall x.1.1 x.2) x.2 s := by
    filter_upwards [hns, he] with x hx hl
    rwa [← hl]
  exact P1013.ae_wallCampbell_iff.1 h1

#print axioms Gap2_of
end CriticalFK.P1090
