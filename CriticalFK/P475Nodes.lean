import CriticalFK.P475Tree
import CriticalFK.S44StatementsNodes

/-! P475, part 14: **almost sure properties at all nodes.** `desc` is the common form of the two trees (`S44.treeStates`: children by their
number; `S44.launchStates`: children by the label of the jump). `ae_nodes`: a property of (constant, rooted disk, fraction, field) which holds
almost surely for every input near the critical disks holds almost surely at every node of the tree. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P475
open S05
open S07 (freshMarked Node freshTreeUniforms RecursiveInput LaunchState CriticalBranch)
open S44 (levelLaw critLaw signedSample cutConst cutField inheritedConstant initialLaunch childLaunch branchInField)

/-! ## The trees -/

/-- How the child with a given label is found. -/
abbrev Pick := CriticalBranch → ℕ → Option (PinchDisk S05.D)

def desc (pk : Pick) (U : Node → ℝ) : Node → Option LaunchState → Node → Option LaunchState
  | _, none, _ => none
  | _, some s, [] => some s
  | v, some s, j :: rest =>
    match pk s.branch j with
    | none => none
    | some ch => desc pk U (v ++ [j]) (some (childLaunch s ch (U (v ++ [j])))) rest

/-- The root. -/
def rt (b : ℝ) (w : RecursiveInput) : LaunchState := initialLaunch (freshMarked w.1 (w.2.2 [])) b w.2.1

/-- The node `v`. -/
def nd (pk : Pick) (b : ℝ) (w : RecursiveInput) (v : Node) : Option LaunchState := desc pk w.2.2 [] (some (rt b w)) v

/-- The children by their number. -/
def byNum : Pick := fun b j => b.exploration.offspring j

theorem desc_num (U : Node → ℝ) : ∀ (r : Node) (v : Node) (o : Option LaunchState), S44.descend U v o r = desc byNum U v o r
  | r, _, none => by cases r <;> rfl
  | [], _, some s => rfl
  | j :: r, v, some s => by
    simp only [S44.descend, desc, byNum]
    cases h : s.branch.exploration.offspring j with
    | none => rfl
    | some ch => exact desc_num U r _ _

theorem desc_jump (U : Node → ℝ) : ∀ (r : Node) (v : Node) (o : Option LaunchState), S44.launchDescend U v o r = desc S11.jumpChild U v o r
  | r, _, none => by cases r <;> rfl
  | [], _, some s => rfl
  | j :: r, v, some s => by
    simp only [S44.launchDescend, desc]
    cases h : S11.jumpChild s.branch j with
    | none => rfl
    | some ch => exact desc_jump U r _ _

theorem tree_nd (c : ℝ) (w : RecursiveInput) (v : Node) : S44.treeStates c w v = nd byNum c w v := desc_num _ _ _ _

theorem jump_nd (c : ℝ) (w : (S05.D × Fld dWin) × (Node → ℝ)) (v : Node) : S44.nodeAt c v w = nd S11.jumpChild c (w.1.1, w.1.2, w.2) v :=
  desc_jump _ _ _ _

/-- The same launch, seen in an ancestor of its ancestor. -/
def pre (f : ℂ → ℂ) (s : LaunchState) : LaunchState := { s with intoAncestor := f ∘ s.intoAncestor }

variable {pk : Pick}

theorem desc_pre (f : ℂ → ℂ) (U : Node → ℝ) : ∀ (r : Node) (v : Node) (o : Option LaunchState),
    desc pk U v (o.map (pre f)) r = (desc pk U v o r).map (pre f)
  | r, _, none => by cases r <;> rfl
  | [], _, some s => rfl
  | j :: r, v, some s => by
    simp only [Option.map_some, desc]
    change (match pk s.branch j with | none => none | some ch => _) = _
    cases h : pk s.branch j with
    | none => rfl
    | some ch => exact desc_pre f U r (v ++ [j]) (some (childLaunch s ch (U (v ++ [j]))))

theorem desc_tl (k : ℕ) (U : Node → ℝ) : ∀ (r : Node) (v : Node) (o : Option LaunchState), desc pk U (k :: v) o r = desc pk (tl k U) v o r
  | r, _, none => by cases r <;> rfl
  | [], _, some s => rfl
  | j :: r, v, some s => by
    simp only [desc]
    cases h : pk s.branch j with
    | none => rfl
    | some ch => exact desc_tl k U r (v ++ [j]) (some (childLaunch s ch (U (k :: (v ++ [j])))))

/-- **The first step**: below the child the tree is the tree of the child. -/
theorem nd_cons (b : ℝ) (w : RecursiveInput) (k : ℕ) (v : Node) : nd pk b w (k :: v) = match pk (rt b w).branch k with
    | none => none
    | some ch => (nd pk (inheritedConstant (rt b w) ch) (ch.disk, cutField w.2.1 ch, tl k w.2.2) v).map (pre ch.chart) := by
  show desc pk w.2.2 [] (some (rt b w)) (k :: v) = _
  simp only [desc]
  cases h : pk (rt b w).branch k with
  | none => rfl
  | some ch =>
    show desc pk w.2.2 [k] (some (childLaunch (rt b w) ch (w.2.2 [k]))) v = _
    rw [desc_tl]
    exact desc_pre ch.chart (tl k w.2.2) v [] (some (rt (inheritedConstant (rt b w) ch) (ch.disk, cutField w.2.1 ch, tl k w.2.2)))

/-! ## Properties at the nodes -/

variable {ρ : Measure ℝ} [IsFiniteMeasure ρ] {μ : Measure S05.D} [IsFiniteMeasure μ]

/-- A property of (constant, disk, fraction, field) which holds almost surely for all inputs near the critical disks. -/
def Always (Q : ℝ → S05.D → ℝ → Fld dWin → Prop) : Prop :=
  ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ], (∀ᵐ l ∂ρ, 0 < l) → ∀ (μ : Measure S05.D) [IsFiniteMeasure μ], Near ρ μ → ∀ b,
    ∀ᵐ w ∂μ.prod (un.prod (levelLaw b)), Q b w.1 w.2.1 w.2.2

/-- The launch `st` comes from an input with the property `Q`. -/
def From (Q : ℝ → S05.D → ℝ → Fld dWin → Prop) (st : LaunchState) : Prop :=
  ∃ d u, st.branch = branchInField (freshMarked d u) st.constant st.auxiliary ∧ Q st.constant d u st.auxiliary

theorem cutConst_cases (b : ℝ) (ch : PinchDisk S05.D) : cutConst b ch = b ∨ cutConst b ch = b - 2 * S10.heightGap ∨
    cutConst b ch = b + 2 * S10.heightGap := by
  unfold cutConst; split_ifs <;> simp

/-- **A property at all nodes.** -/
theorem ae_nodes (h1 : S43.U6_1a) (ht : S44.Q13_trunk) (he : S44.CritMap_exists) (hu : S44.TourUnique) (hq : S44.Q13_transport)
    (hf : S44.Q13_fresh) (h5 : S44.P5_3) (hpk : ∀ b k ch, pk b k = some ch → ∃ n, b.exploration.offspring n = some ch)
    {Q : ℝ → S05.D → ℝ → Fld dWin → Prop} (hQ : Always Q)
    (hc : ∀ b d u J, Q b d u J → ∀ n ch, kid b d J u n = some ch → inheritedConstant (initialLaunch (freshMarked d u) b J) ch = cutConst b ch) :
    ∀ (v : Node) (ρ : Measure ℝ) [IsFiniteMeasure ρ], (∀ᵐ l ∂ρ, 0 < l) → ∀ (μ : Measure S05.D) [IsFiniteMeasure μ], Near ρ μ → ∀ b,
      ∀ᵐ w ∂Lw μ b, ∀ st, nd pk b w v = some st → From Q st := by
  intro v
  induction v with
  | nil =>
    intro ρ _ hρ μ _ hn b
    filter_upwards [(root_law b).quasiMeasurePreserving.ae (hQ ρ hρ μ hn b)] with w hw st hst
    obtain rfl := Option.some.inj hst
    exact ⟨w.1, w.2.2 [], rfl, hw⟩
  | cons k v ih =>
    intro ρ _ hρ μ _ hn b
    have hm := mkd_marks (hn.ok hρ)
    obtain ⟨ρ', f1, f2, f3⟩ := kids_null h1 ht he hu hq h5 hρ
    have D : ∀ n, Data n ((mkd μ).prod critLaw) := fun n => (exists_data he hm n).some
    have key : ∀ n b', ∀ᵐ w ∂Lw μ b, signedSample b (rc k w).1 ∈ (D n).E b b' → ∀ st, nd pk b' (sub (D n) b k w) v = some st → From Q st := by
      intro n b'
      have mK := (D n).mE b b'
      have s := step_law hq hf hm (D n) mK subset_rfl k
      have hn' : Near ρ' (kl (D n) μ b ((D n).E b b')) := near_kid hq hm (f3 μ hn b) (D n) mK subset_rfl
      have h := s.quasiMeasurePreserving.ae (ih ρ' f2 _ hn' b')
      have mE : MeasurableSet {w | signedSample b (rc k w).1 ∈ (D n).E b b'} :=
        ((sample_meas hq b).comp (measurable_fst.comp (rc_law (μ := μ) k b).measurable)) mK
      exact (ae_restrict_iff' mE).1 h
    have a1 : ∀ᵐ w ∂Lw μ b, ∀ n, ((kidm b (rc k w).1 n).isSome ↔ signedSample b (rc k w).1 ∈ (D n).V) ∧
        ∀ ch, kidm b (rc k w).1 n = some ch → S44.cutConst b ch = b + (D n).k (signedSample b (rc k w).1) ∧
          ch.disk = (D n).h (signedSample b (rc k w).1) ∧ S44.cutField (rc k w).1.2 ch = (D n).fld b (rc k w).1 := by
      have := level_prob b
      refine (rc_law (μ := μ) k b).quasiMeasurePreserving.ae (p := fun q => ∀ n, ((kidm b q.1 n).isSome ↔ signedSample b q.1 ∈ (D n).V) ∧
        ∀ ch, kidm b q.1 n = some ch → S44.cutConst b ch = b + (D n).k (signedSample b q.1) ∧
          ch.disk = (D n).h (signedSample b q.1) ∧ S44.cutField q.1.2 ch = (D n).fld b q.1) ?_
      exact Measure.quasiMeasurePreserving_fst.ae (ae_all_iff.2 fun n => data_spec hq hm (D n) b)
    filter_upwards [a1, (root_law b).quasiMeasurePreserving.ae (hQ ρ hρ μ hn b), ae_all_iff.2 fun n => key n b,
      ae_all_iff.2 fun n => key n (b - 2 * S10.heightGap), ae_all_iff.2 fun n => key n (b + 2 * S10.heightGap)] with w c1 c2 k1 k2 k3 st hst
    rw [nd_cons] at hst
    cases hp : pk (rt b w).branch k with
    | none => rw [hp] at hst; exact absurd hst (by simp)
    | some ch =>
      rw [hp] at hst
      obtain ⟨n, hn1⟩ := hpk _ _ _ hp
      have hn2 : kid b w.1 w.2.1 (w.2.2 []) n = some ch := hn1
      obtain ⟨e1, e2, e3⟩ := (c1 n).2 ch hn2
      have hV := (c1 n).1.1 (by show (kidm b (rc k w).1 n).isSome; rw [show kidm b (rc k w).1 n = some ch from hn2]; rfl)
      have e4 := hc _ _ _ _ c2 n ch hn2
      have key' : signedSample b (rc k w).1 ∈ (D n).E b (cutConst b ch) → ∀ st, nd pk (cutConst b ch) (sub (D n) b k w) v = some st → From Q st := by
        rcases cutConst_cases b ch with h | h | h
        · rw [h]; exact k1 n
        · rw [h]; exact k2 n
        · rw [h]; exact k3 n
      obtain ⟨st', h1', rfl⟩ := Option.map_eq_some_iff.1 hst
      have e5 : sub (D n) b k w = (ch.disk, cutField w.2.1 ch, tl k w.2.2) := Prod.ext e2.symm (Prod.ext e3.symm rfl)
      have h := key' ⟨hV, e1.symm⟩ st' (by rw [e5, ← e4]; exact h1')
      exact h

end CriticalFK.P475
