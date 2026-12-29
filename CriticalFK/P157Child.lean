import CriticalFK.P157Sum
import CriticalFK.P157Couple
import CriticalFK.P157Node

/-! P157: the disk of a node, addressed by the jump labels; its law as a quantum surface, from the
marked law of its parent with ONE selected jump. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P157
open S07 P156 S05

variable {c s : ℝ} {w : Smp} {Q : Measure Smp}

/-- The disk of a node. -/
def dn (c : ℝ) (w : Smp) (a : List ℕ) : S05.D := (jumpBranch c w a).parent.disk

lemma measurable_parentDisk : Measurable fun b : CriticalBranch => b.parent.disk := by
  have h1 : Measurable fun b : CriticalBranch => b.parent :=
    (comap_measurable (fun b : CriticalBranch => (b.parent, b.exploration))).fst
  have h2 : Measurable fun x : S05.Component S05.D => x.disk :=
    (comap_measurable (fun x : S05.Component S05.D => (x.disk, x.chart, x.source, x.target, x.prime, x.boundary))).fst
  exact h2.comp h1

lemma treeBranch_some {v : Node} {st : LaunchState} (h : treeStates c w.1 v = some st) :
    treeBranch c w v = st.branch := by simp only [treeBranch, h]

lemma cut_offspring {b : CriticalBranch} {k n : ℕ} (h : cutIndex b k = some n) : ∃ j ch, jumpEnumeration (branchPath b) k = some j ∧
    b.exploration.offspring n = some ch ∧ jumpComponent b j.1 j.2 = some ch := by
  unfold cutIndex at h
  cases hj : jumpEnumeration (branchPath b) k with
  | none => simp [hj] at h
  | some j =>
    simp only [hj] at h
    split_ifs at h with hx
    have hn := Option.some.inj h
    obtain ⟨ch, h1, h2⟩ := Nat.find_spec hx
    rw [hn] at h1
    refine ⟨j, ch, rfl, h1, ?_⟩
    rw [jumpComponent, dite_eq_left hx, hn, h1]

/-- The node of a list of labels is present. -/
lemma node_state (a : List ℕ) : ∀ v, jumpNode c w a = some v → ∃ st, treeStates c w.1 v = some st := by
  induction a using List.reverseRecOn with
  | nil => intro v h; rw [← Option.some.inj h]; exact ⟨_, states_nil⟩
  | append_singleton a k ih =>
    intro v h
    rw [jumpNode_snoc] at h
    obtain ⟨u, hu, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 h2
    obtain ⟨st, hst⟩ := ih u hu
    rw [treeBranch_some hst] at hn
    obtain ⟨j, ch, -, h1, -⟩ := cut_offspring hn
    exact ⟨_, states_snoc.2 ⟨st, ch, hst, h1, rfl⟩⟩

/-- The disk of a child is the disk read at the jump. -/
lemma child_payload {a : List ℕ} {k : ℕ} {u : Node} (h : jumpNode c w (a ++ [k]) = some u) :
    ∃ j, jumpEnumeration (pth c a w) k = some j ∧ ∀ f, branchJumpPayload (jumpBranch c w a) j f = f (dn c w (a ++ [k])) := by
  have h0 := h
  rw [jumpNode_snoc] at h
  obtain ⟨v, hv, h2⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 h2
  obtain ⟨st, hst⟩ := node_state a v hv
  have hb : jumpBranch c w a = treeBranch c w v := jumpBranch_some hv
  obtain ⟨j, ch, hj, h1, h3⟩ := cut_offspring hn
  refine ⟨j, by rw [← hj, ← hb], fun f => ?_⟩
  have h4 : treeStates c w.1 (v ++ [n]) = some (childLaunch st ch (w.1.2.2 (v ++ [n]))) := by
    rw [treeBranch_some hst] at h1
    exact states_snoc.2 ⟨st, ch, hst, h1, rfl⟩
  have h5 : dn c w (a ++ [k]) = ch.disk := by
    unfold dn; rw [jumpBranch_some h0, treeBranch_some h4]; rfl
  rw [h5, hb]
  have h6 : S05.cutAt (treeBranch c w v).exploration j.1 (toBool j.2) = some ch := h3
  simp only [branchJumpPayload, S05.jumpPayload, h6]

lemma aem_disk (hT : TreeMarkedLaw s Q c) (m : ℕ) (a : List ℕ) :
    AEMeasurable (fun w => dn c w a) (Q.restrict (Ev c m a)) :=
  measurable_parentDisk.comp_aemeasurable (ev_law hT m a).1

/-- **The class of the disk of a node** has the law of a critical disk of the length of the node. -/
theorem child_law (hT : TreeMarkedLaw s Q c) (m : ℕ) (a : List ℕ) (k : ℕ) {f : S05.D → ℝ≥0∞} (mf : Measurable f)
    (hf : S05.RootInvariant 2 f) (hf1 : ∀ d, f d ≤ 1) :
    ∫⁻ w in Ev c m (a ++ [k]), f (dn c w (a ++ [k])) ∂Q =
      ∫⁻ w in Ev c m (a ++ [k]), ∫⁻ d, f d ∂S05.K 2 (nodeLength s c w (a ++ [k])) ∂Q := by
  have hE := P142.isJumpEnumeration
  have hX := ev_aem_path hT m a
  let pick : CornerPath → Fin 1 → ℝ≥0 × Side := fun v _ => (jumpEnumeration v k).getD (0, S07.Side.left)
  let A : Set CornerPath := {v | Al m a.length v k}
  have hA : MeasurableSet A := measurableSet_al m _ k
  have hk : Measurable fun v => jumpEnumeration v k := (measurable_pi_apply k).comp hE.1
  have hc : Measurable fun o : Option (ℝ≥0 × Side) =>
      ((if o.isSome then 1 else 0 : ℕ), o.getD (0, .left)) := comap_measurable _
  have hpick : Measurable pick := Measurable.of_eval fun _ => (hc.comp hk).snd
  have h := (ev_law hT m a).2.2.2 1 pick hpick (fun v => Function.injective_of_subsingleton _) (fun _ => f)
    (fun _ => mf) (fun _ => hf) (fun _ => hf1) A hA (fun v hv i => by
      obtain ⟨j, hj⟩ := al_jump hv
      refine ((hE.2 v).1 _).2 ⟨k, ?_⟩
      change _ = some ((jumpEnumeration v k).getD _)
      rw [hj]; rfl)
  simp only [Finset.univ_unique, Finset.prod_singleton] at h
  have hB : NullMeasurableSet ((fun w => branchPath (jumpBranch c w a)) ⁻¹' A) (Q.restrict (Ev c m a)) := hX.nullMeasurable hA
  have hr : (Q.restrict (Ev c m a)).restrict ((fun w => branchPath (jumpBranch c w a)) ⁻¹' A) = Q.restrict (Ev c m (a ++ [k])) := by
    rw [Measure.restrict_restrict₀ hB, Ev_snoc]; rfl
  rw [hr] at h
  have hN := ev_nodes hT m (a ++ [k])
  have hp : ∀ᵐ w ∂Q.restrict (Ev c m (a ++ [k])), ∃ j, jumpEnumeration (pth c a w) k = some j ∧
      ∀ f, branchJumpPayload (jumpBranch c w a) j f = f (dn c w (a ++ [k])) := by
    filter_upwards [hN.2] with w hw
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hw
    exact child_payload hu
  have hpk : ∀ {w : Smp} {j}, jumpEnumeration (pth c a w) k = some j → pick (branchPath (jumpBranch c w a)) default = j := by
    intro w j hj
    change (jumpEnumeration (pth c a w) k).getD _ = j
    rw [hj]; rfl
  refine Eq.trans (lintegral_congr_ae ?_) (h.trans (lintegral_congr_ae ?_))
  · filter_upwards [hp] with w hw
    obtain ⟨j, hj, h1⟩ := hw
    rw [hpk hj, h1]
  · filter_upwards [hp] with w hw
    obtain ⟨j, hj, -⟩ := hw
    rw [hpk hj, nodeLength_snoc]
    have : jumpSize (pth c a w) k = |sideJump (branchPath (jumpBranch c w a)) j.2 j.1| := by
      unfold jumpSize; rw [hj]
    rw [this]; rfl

end CriticalFK.P157
