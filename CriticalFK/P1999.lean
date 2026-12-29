import CriticalFK.P1999Node
import CriticalFK.P1999Curve
import CriticalFK.P1999Reads
import CriticalFK.P1999Meas

/-! P1999: **`P1948.Gap1`.** The reading Ψ is Borel (`psi_measurable`) and does not see the root of the disk (`rootless`): the seeds of the disk with
the turned root are those of the disk with the source seed turned, under an injective change of the keys. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P1999
open ST1 S03 I01 P1948 P526 P1768

section dur
variable {p : ℕ} {D E : Disk p}

/-- The duration of the first exploration, read in a cap. -/
def dur (J : JoinedDisk p D) (s : Seeds) (P : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((callerTrace (J.sample,s) (capCaller J s)).length / F05.peelingTime P)

theorem moves_dur {J : JoinedDisk p D} (hJ : joinedDisk D = some J) (P unit : ℝ) (s : Seeds) : Moves P unit D s ↔ dur J s P ≠ 0 := by
  have h : diskFreshTree D s P unit [] = .inr (callerNode (J.sample,s) (capCaller J s) (Encodable.encode ([] : List ℕ)) P unit) := by
    unfold diskFreshTree
    rw [hJ]
    rfl
  unfold Moves
  rw [h]
  constructor
  · rintro ⟨v, hv, h0⟩; cases hv; exact h0
  · intro h0; exact ⟨_, rfl, h0⟩

theorem dur_view {J : JoinedDisk p D} {K : JoinedDisk p E} {s s' : Seeds} {P unit : ℝ} (h : capTurned J s P unit = capTurned K s' P unit) :
    dur J s P = dur K s' P := by
  have h1 := congrFun h []
  unfold capTurned at h1
  rw [Function.update_self, Function.update_self] at h1
  exact congrArg (fun v : S12.PrimaryNode => v.2.2.2.2.1) (Sum.inr.inj h1)

theorem steps_of_dur {J : JoinedDisk p D} {s : Seeds} {P : ℝ} (h : dur J s P ≠ 0) : callerTrace (J.sample,s) (capCaller J s) ≠ [] := by
  intro h0
  apply h
  unfold dur
  rw [h0]; simp
end dur

theorem rootless : Rootless Psi := by
  intro u P unit p D E i k hkp hr hD hE
  have hp : 0 < p := by omega
  obtain ⟨J,hJ⟩ := Option.ne_none_iff_exists'.1 hD
  obtain ⟨K,hK⟩ := Option.ne_none_iff_exists'.1 hE
  have eJ := P1118.joined_exact hJ
  have eK := P1118.joined_exact hK
  obtain ⟨r,hr'⟩ := (P651.isReroot_iff D E).1 hr
  let J' : JoinedDisk p E := turned hp hr' J
  have eJ' : J'.Exact := P911.turnCap_exact hr' hp J eJ
  have hkey : J'.interior.key = J.interior.key := turned_key hp hr' J
  obtain ⟨f,f1,f2,f3⟩ := cap_step answers_of capStep_of hp J' K eJ' eK
  let κ : SeedKey := (1,J.interior.key,0)
  let τ := turnSeed κ (-(i / p : ℝ))
  have hφ : MeasurePreserving (fun s : Seeds => τ s ∘ f) seedsLaw seedsLaw := by
    have h1 : MeasurePreserving (fun s : Seeds => s ∘ f) seedsLaw seedsLaw := ⟨by fun_prop, P659.seeds_reindex f1⟩
    exact h1.comp (turnSeed_law κ _)
  have sD : ∀ s, sourceSlot D s = capSlot J s := fun s => by unfold sourceSlot; rw [hJ]; rfl
  have sE : ∀ s, sourceSlot E s = capSlot K s := fun s => by unfold sourceSlot; rw [hK]; rfl
  have hslot : ∀ s : Seeds, (∀ q, s q ∈ Ico (0:ℝ) 1) → capSlot J s = (i + capSlot J' (τ s)) % p := fun s hs => by
    have h1 := slot_turned hp i (hs κ)
    have h2 : capSlot J' (τ s) = P1311.spot p (Int.fract (s κ + -(i / p : ℝ))) := by
      unfold capSlot sourceSeed
      rw [hkey]
      change ((cyclicSlot p (τ s κ)).map Fin.val).getD 0 = _
      simp only [τ, turnSeed, Function.update_self]; rfl
    rw [h2, ← h1]; rfl
  have hlt : ∀ s, capSlot J' s < p := fun s => P1819.spot_lt hp _
  have hev : ∀ s : Seeds, (∀ q, s q ∈ Ico (0:ℝ) 1) → (capSlot J s = (i+k) % p ↔ capSlot J' (τ s) = k) := fun s hs => by
    rw [hslot s hs]
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    have h1 : i + capSlot J' (τ s) ≡ i + k [MOD p] := h
    have h2 := Nat.ModEq.add_left_cancel' i h1
    have h3 : capSlot J' (τ s) % p = k % p := h2
    rwa [Nat.mod_eq_of_lt (hlt _), Nat.mod_eq_of_lt hkp] at h3
  have hkin : ∀ s : Seeds, (∀ q, s q ∈ Ico (0:ℝ) 1) → capSlot J s = (i+k) % p → Kin hp hr' J s (τ s) k := fun s hs h =>
    ⟨fun q hq => Function.update_of_ne hq _ _, hkp, h, (hev s hs).1 h⟩
  have hdur : ∀ s : Seeds, (∀ q, s q ∈ Ico (0:ℝ) 1) → capSlot J s = (i+k) % p → dur J s P = dur K (τ s ∘ f) P := fun s hs h => by
    have h1 : dur J' (τ s) P = dur J s P := by
      have := (hkin s hs h).trace
      exact congrArg (fun l : List (PeelEvent (representative J.sample.1)) => ENNReal.ofReal ((l.length : ℝ) / F05.peelingTime P)) this
    rw [← h1]
    exact dur_view (unit := unit) (congrArg Prod.fst (f3 (τ s) P unit u))
  have hB : MeasurableSet {s | sourceSlot E s = k ∧ Moves P unit E s} := (sourceSlot_disc E k).inter (moves_meas E P unit)
  refine map_turn hφ hB (diskView_meas psi_measurable u P unit E) ?_ ?_
  · filter_upwards [fair_ae] with s hs
    change (sourceSlot D s = _ ∧ Moves P unit D s) ↔ (sourceSlot E _ = k ∧ Moves P unit E _)
    rw [sD, sE, f2, moves_dur hJ, moves_dur hK, ← hev s hs]
    exact and_congr_right fun h => by rw [hdur s hs h]
  · filter_upwards [fair_ae] with s hs h
    have h0 : capSlot J s = (i+k) % p := (sD s).symm.trans h.1
    have hne := steps_of_dur ((moves_dur hJ P unit s).1 h.2)
    have Q := hkin s hs h0
    have h1 := answers_of _ _ _ _ _ _ _ (Q.same eJ hne) u
    rw [view_cap hJ, view_cap hK, ← f3 (τ s) P unit u, Q.view eJ hne P unit, h1]
    rfl

/-- **The task.** -/
theorem Gap1_of : P1948.Gap1 := ⟨psi_measurable, rootless⟩
end CriticalFK.P1999
#print axioms CriticalFK.P1999.Gap1_of
