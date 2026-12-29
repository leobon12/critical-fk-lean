import CriticalFK.P610Chart
import CriticalFK.P610Marked

/-! P610: jointly measurable charts for the beads and cells. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P610
open P467 S41 S44

theorem exists_pieceMap (s t : Side) (k : ℕ) :
    ∃ f : (Duo × Curve) × ℂ → ℂ, Measurable f ∧
      ∀ q z, z ∈ H → f (q, z) = pieceChart s t q k z := by
  have emb : MeasurableEmbedding (Prod.map id Subtype.val : (Duo × Curve) × H → (Duo × Curve) × ℂ) :=
    MeasurableEmbedding.id.prodMap (MeasurableEmbedding.subtype_coe QuantumZipper.isOpen_H.measurableSet)
  obtain ⟨f, mf, hf⟩ := emb.exists_measurable_extend (measurable_pieceChart s t k) (fun _ => ⟨(0 : ℂ)⟩)
  exact ⟨f, mf, fun q z hz => congrFun hf (q, ⟨z, hz⟩)⟩

def pieceMap (s t : Side) (k : ℕ) : (Duo × Curve) × ℂ → ℂ := (exists_pieceMap s t k).choose
theorem measurable_pieceMap (s t : Side) (k : ℕ) : Measurable (pieceMap s t k) := (exists_pieceMap s t k).choose_spec.1
theorem pieceMap_eq (s t : Side) (k : ℕ) (q : Duo × Curve) {z : ℂ} (hz : z ∈ H) :
    pieceMap s t k (q, z) = pieceChart s t q k z := (exists_pieceMap s t k).choose_spec.2 q z hz

def beadDuo (s : Side) (σ : List ℕ) (x : Duo) : Duo := ((mb s σ x).getD (0, 0)).2
theorem measurable_beadDuo (s : Side) (σ : List ℕ) : Measurable (beadDuo s σ) :=
  ((S13C2.meas_getD (0, (0 : Duo))).comp (measurable_mb s σ)).snd

def beadMap (s : Side) : List ℕ → Duo × ℂ → ℂ
  | [], p => p.2
  | k :: σ, p => beadMap s σ (p.1, pieceMap (if σ = [] then s else s.opp) s.opp k
      ((beadDuo s σ p.1, nodeLine s σ.length (beadDuo s σ p.1).2), p.2))

theorem measurable_beadMap (s : Side) : ∀ σ, Measurable (beadMap s σ)
  | [] => measurable_snd
  | k :: σ => (measurable_beadMap s σ).comp (measurable_fst.prodMk
      ((measurable_pieceMap _ _ _).comp (((measurable_beadDuo s σ).comp measurable_fst).prodMk
        ((measurable_node s σ.length).comp (((measurable_beadDuo s σ).comp measurable_fst).snd)) |>.prodMk measurable_snd)))

theorem beadDuo_eq {x : Duo}
    (ht : ∀ s σ v, mb s σ x = some v → NodeOK s σ.length v.2)
    {s : Side} {σ : List ℕ} {v : Node} (hv : bead s x σ = some v) : beadDuo s σ x = v.duo := by
  have h := bead_mb ht s σ
  rw [hv] at h
  simp only [beadDuo, ← h, Option.map_some, Option.getD_some, nd]

theorem beadMap_eq {x : Duo}
    (ht : ∀ s σ v, mb s σ x = some v → NodeOK s σ.length v.2)
    (s : Side) (σ : List ℕ) {v : Node} (hv : bead s x σ = some v) {z : ℂ} (hz : z ∈ H) :
    beadMap s σ (x, z) = localCoord v.chart z := by
  induction σ generalizing v z with
  | nil =>
    have ev : v = ⟨0, x, id⟩ := (Option.some.inj hv).symm
    subst v
    rfl
  | cons k σ ih =>
    obtain ⟨u, hu, huv⟩ := Option.bind_eq_some_iff.1 hv
    have hm : mb s σ x = some (nd u) := by rw [← bead_mb ht s σ, hu]; rfl
    have hok := ht s σ (nd u) hm
    unfold Node.piece at huv
    obtain ⟨p, hp, ev⟩ := Option.map_eq_some_iff.1 huv
    subst v
    have hpc := (P468.cutList_entry hp).1
    have ep := (pieceMap_eq (if σ = [] then s else s.opp) s.opp k
      (u.duo, nodeLine s σ.length u.duo.2) hz).trans
      (pieceChart_eq hok.gc (hok.side _) hp hz).symm
    rw [beadMap, beadDuo_eq ht hu, ep]
    dsimp only [nd, Prod.fst, Prod.snd]
    rw [ih hu ((S13S1.conf_piece hpc).maps hz)]
    exact (P468.localCoord_comp_piece hpc u.chart hz).symm

def cellMap (s : Side) (σ : List ℕ) (p : Duo × ℂ) : ℂ :=
  beadMap s σ (p.1, pieceMap s s.opp 0
    ((beadDuo s σ p.1, nodeLine s σ.length (beadDuo s σ p.1).2), p.2))

theorem measurable_cellMap (s : Side) (σ : List ℕ) : Measurable (cellMap s σ) :=
  (measurable_beadMap s σ).comp (measurable_fst.prodMk
    ((measurable_pieceMap _ _ _).comp (((measurable_beadDuo s σ).comp measurable_fst).prodMk
      ((measurable_node s σ.length).comp (((measurable_beadDuo s σ).comp measurable_fst).snd)) |>.prodMk measurable_snd)))

theorem cellMap_eq {x : Duo}
    (ht : ∀ s σ v, mb s σ x = some v → NodeOK s σ.length v.2)
    {s : Side} {σ : List ℕ} {v : Node} (hv : cell s x σ = some v) {z : ℂ} (hz : z ∈ H) :
    cellMap s σ (x, z) = localCoord v.chart z := by
  obtain ⟨hσ, u, k, hu, huv⟩ := P468.cell_entry hv
  have hm : mb s σ x = some (nd u) := by rw [← bead_mb ht s σ, hu]; rfl
  have hok := ht s σ (nd u) hm
  have hk : k = 0 := (hok.one ((fun e => hσ (List.length_eq_zero_iff.1 e))) k).1
    ((hok.isSome s k).1 (by rw [huv]; rfl))
  subst k
  unfold Node.piece at huv
  obtain ⟨p, hp, ev⟩ := Option.map_eq_some_iff.1 huv
  subst v
  have hpc := (P468.cutList_entry hp).1
  have ep := (pieceMap_eq s s.opp 0 (u.duo, nodeLine s σ.length u.duo.2) hz).trans
    (pieceChart_eq hok.gc (hok.side s) hp hz).symm
  rw [cellMap, beadDuo_eq ht hu, ep]
  dsimp only [nd, Prod.fst, Prod.snd]
  rw [beadMap_eq ht s σ hu ((S13S1.conf_piece hpc).maps hz)]
  exact (P468.localCoord_comp_piece hpc u.chart hz).symm

end CriticalFK.P610

#print axioms CriticalFK.P610.cellMap_eq
