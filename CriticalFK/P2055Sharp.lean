import CriticalFK.P2055Make
import CriticalFK.P2056Det

/-! P2055, part 5: **the moved exploration is sharp and `P1993.Moved`** (`moved_of`). Mates of callers and `P1998.Partner` are the same (`mate_partner`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall Frame
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2055
open CriticalFK.I01
open S11
open K13 (Slice Data Met caller quantum branchOf)
open P1622 (Explored)
open P701 (affineSphere)
open P1993 (Sharp Moved)

variable {z a : ℂ} {t : ℝ}

/-- All that is used of one exploration to move it. -/
structure Able (z a : ℂ) (D : Data) : Prop where
  ground : Ground z a D.1
  sharp : Sharp D
  runs : ∀ n, Met D.1 n → Runs D.1 n

/-- The moved data. -/
def data (t : ℝ) (z : ℂ) (ha : a ≠ 0) (D : Data) : Data := (slice t z ha D.1,(P1917.aff z a ha).symm D.2)

variable {D : Data}

/-- **Every caller has a mate, and is one.** -/
theorem mate_forth (ha : a ≠ 0) (h : Able z a D) {n : ℕ} (hn : Met D.1 n) : ∃ n', Mate t z ha D.1 (data t z ha D).1 n n' := by
  obtain ⟨n', T⟩ := mate_of (σ' := slice t z ha D.1) ha h.ground.fields (centre ha h.ground) hn
  exact ⟨n', mate_twin ha h.ground T⟩

theorem mate_back' (ha : a ≠ 0) (h : Able z a D) {n' : ℕ} (hn : Met (data t z ha D).1 n') : ∃ n, Mate t z ha D.1 (data t z ha D).1 n n' := by
  obtain ⟨n, T⟩ := mate_back (σ' := slice t z ha D.1) ha h.ground.fields (centre ha h.ground) hn
  exact ⟨n, mate_twin ha h.ground T⟩

theorem sharp_data (ha : a ≠ 0) (h : Able z a D) : Sharp (data t z ha D) := by
  refine ⟨h.ground.fields.nice', fun n' hn => ?_, fun n' hn => ?_, fun n' hn => ?_, fun n' hn => ?_, fun n' k hn _ => ?_, fun n' hn k => ?_⟩ <;>
    obtain ⟨n, M⟩ := mate_back' ha h hn
  · exact M.valid rfl (h.sharp.charts n M.twin.met)
  · rw [M.disk]; exact disk_resc (h.sharp.disks n M.twin.met) _
  · unfold K13.rim; rw [M.disk]; exact rim_resc (h.sharp.rims n M.twin.met) _
  · have R := h.runs n M.twin.met
    show (quantum (data t z ha D).1 n').Pulls 0 _ (unitScalar K13.depth (K13.alone (data t z ha D).1).1 0 n')
    rw [M.scalar R.fits R.reads]; exact M.reads R.fits R.reads
  · exact M.node (h.runs n M.twin.met) k
  · rw [M.target]; exact h.sharp.ends n M.twin.met k

theorem kind_one {k l : Fin 3} (h : k ≠ 1) (h' : l ≠ 1) (e : k = 0 ↔ l = 0) : k = l := by revert k l; decide

/-- The callers read signed field and central slot only. -/
theorem caller_same {σ σ' : Slice} (h1 : σ.1.1 = σ'.1.1) (h2 : σ.1.2.2.1 = σ'.1.2.2.1) (n : ℕ) : caller σ n = caller σ' n ∧ (Met σ n ↔ Met σ' n) := by
  obtain ⟨⟨J, R, i, Q⟩, e⟩ := σ
  obtain ⟨⟨J', R', i', Q'⟩, e'⟩ := σ'
  dsimp only at h1 h2
  subst h1 h2
  exact ⟨rfl, Iff.rfl⟩

/-- A partner is a mate. -/
theorem partner_mate (ha : a ≠ 0) (h : Able z a D) {k k' : ℕ} (hk : Met D.1 k) (hP : P1998.Partner z a D (data t z ha D) k k') : Mate t z ha D.1 (data t z ha D).1 k k' := by
  unfold P1998.Partner at hP
  by_cases h1 : z = 0 ∧ a = 1
  · rw [ite_eq_left h1] at hP
    subst hP
    obtain ⟨n', M⟩ := mate_forth (t := t) ha h hk
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨c1, c2⟩ := caller_same (σ := (data t 0 ha D).1) (σ' := D.1) (pull_one _) ((root_spec ha h.ground).1 ⟨rfl, rfl⟩) n'
    have hd := M.twin.dom
    rw [P2056.bk_one, c1] at hd
    have hkk := M.twin.kind
    rw [c1] at hkk
    obtain rfl := slot_one h.ground.fields.fair h.ground.rooted (c2.1 M.twin.met') hk hd hkk
    exact M
  · rw [ite_eq_right h1] at hP
    obtain ⟨b, ⟨⟨-, b1, -⟩, -⟩, ⟨m1, b2, b3⟩, -⟩ := hP
    obtain ⟨n, M⟩ := mate_back' ha h m1
    have e : callerRegion (K13.alone D.1) 0 n = callerRegion (K13.alone D.1) 0 k := by
      have e1 := M.region.symm.trans b3
      exact preimage_injective.2 (P1990.aff_surjective ha) e1
    have hd := P1864.domain_eq (h.sharp.charts n M.twin.met) (h.sharp.charts k hk) e
    have hkk : (caller D.1 n).kind = (caller D.1 k).kind := kind_one M.twin.met.2 hk.2 (by rw [← M.twin.kind, b2, b1])
    obtain rfl := slot_one h.ground.fields.fair h.ground.rooted M.twin.met hk hd hkk
    exact M

/-- A mate has the least number of its region. -/
theorem mate_names (ha : a ≠ 0) (h : Able z a D) {n n' : ℕ} (M : Mate t z ha D.1 (data t z ha D).1 n n') :
    K13.Names (data t z ha D).1 (callerRegion (K13.alone (data t z ha D).1) 0 n') (decide ((caller (data t z ha D).1 n').kind = 0)) n' :=
  P2056.names_of h.ground.fields.fair' (centre (t := t) ha h.ground).right (sharp_data ha h).charts M.twin.met'

/-- **Names go to names.** -/
theorem names_mate (ha : a ≠ 0) (h : Able z a D) {n n' : ℕ} (M : Mate t z ha D.1 (data t z ha D).1 n n') {R : Set Sph} {b : Bool} (hn : K13.Names D.1 R b n) :
    K13.Names (data t z ha D).1 (affineSphere z a ⁻¹' R) b n' := by
  have h1 := mate_names ha h M
  obtain ⟨⟨-, k1, rfl⟩, -⟩ := hn
  rw [M.region] at h1
  have : decide ((caller (data t z ha D).1 n').kind = 0) = b := by
    rw [M.twin.kind]
    cases b
    · exact decide_eq_false fun h => absurd (k1.1 h) Bool.false_ne_true
    · exact decide_eq_true (k1.2 rfl)
  rwa [this] at h1

/-- **`P1993.Moved`.** -/
theorem moved_of (ha : a ≠ 0) {r : Explored} (h : Able z a r.2) : Moved t z a r (moved t z ha r) := by
  refine ⟨rfl, rfl, rfl, ?_, aff_symm z ha _, fun k k' hk hP => ?_, sharp_data ha h⟩
  · by_cases h1 : z = 0 ∧ a = 1
    · rw [ite_eq_left h1]; exact (root_spec ha h.ground).1 h1
    · rw [ite_eq_right h1]; exact (root_spec ha h.ground).2.2
  · have M := partner_mate (t := t) ha h hk hP
    refine ⟨?_, fun i => ?_⟩
    · show affineSphere z a ((quantum (data t z ha r.2).1 k').embed (K13.source (data t z ha r.2).1 k')) = _
      rw [M.embed_fwd, M.source]; rfl
    · show affineSphere z a ((quantum (data t z ha r.2).1 k').embed (K13.target (data t z ha r.2).1 k' i)) = _
      rw [M.embed_fwd, M.target]; rfl

end CriticalFK.P2055
#print axioms CriticalFK.P2055.moved_of
#print axioms CriticalFK.P2055.names_mate
