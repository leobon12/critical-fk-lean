import CriticalFK.P1785Entry
import CriticalFK.P1340
import CriticalFK.K20Tapes

/-! P1785: the root of a fresh entry is the root of query zero in the payload, up to its two sign bits. This is exact at
finite size, as soon as the perimeters of the entries are positive. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1785
open S03 S08 S48 I01 P656 P659 P1291 P559
open P1291 (Good)

section one
variable {k l : ℕ} {x : FiniteSample k} {y : FiniteSample l} {S : Across x y} {twist : Bool}
  {c : FanCaller (ST1.representative x.1.1)} {d : FanCaller (ST1.representative y.1.1)}

theorem related_labels (h : CallerRel S twist c d) (hp : 0 < c.disk.filling.1) (b b' : ℕ) (P u u' : ℝ) :
    (callerNode y d b P u).2.2.2.2.2.2.2 = (callerNode x c b' P u').2.2.2.2.2.2.2 := by
  have hb := h.disks.boundary S.number
  have hi (s : ℕ) : d.disk.boundary.idxOf (S.names s) = c.disk.boundary.idxOf s := by rw [hb, idxOf_map_perm]
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · show (match d.targetAt y j with
      | none => (.inl () : Unit ⊕ ℝ) | some s => .inr ((d.disk.boundary.idxOf s : ℝ) / d.disk.filling.1)) =
      match c.targetAt x j with
      | none => .inl () | some s => .inr ((c.disk.boundary.idxOf s : ℝ) / c.disk.filling.1)
    rw [h.targetAt hp, h.per]
    cases c.targetAt x j with
    | none => rfl
    | some s => simp only [Option.map_some, hi]
  · show (match d.targetAt y j.unpair.1, d.targetAt y j.unpair.2 with
      | some s, some t => (.inr (if d.disk.boundary.idxOf s ≤ d.disk.boundary.idxOf t then 0 else 1) : Unit ⊕ ℕ)
      | _, _ => .inl ()) = match c.targetAt x j.unpair.1, c.targetAt x j.unpair.2 with
      | some s, some t => .inr (if c.disk.boundary.idxOf s ≤ c.disk.boundary.idxOf t then 0 else 1)
      | _, _ => .inl ()
    rw [h.targetAt hp, h.targetAt hp]
    cases c.targetAt x j.unpair.1 <;> cases c.targetAt x j.unpair.2 <;> simp only [Option.map_some, Option.map_none, hi]

/-- Query zero of a disk of positive perimeter and the fresh caller of the disk have the same root. -/
theorem fresh_core (x : FiniteSample k) {D : EmbeddedDisk (ST1.representative x.1.1)} (hD : Located D)
    (hi : Function.Injective D.dart) (hp : 0 < D.filling.1) (sgn : Bool) (P unit : ℝ) (u : Seeds)
    (hu : ∀ J, joinedDisk D.filling.2 = some J → u = localizedDiskSeeds x D J) :
    core (callerTree x (freshCaller x D sgn) P unit []) = core (diskFreshTree D.filling.2 u P unit []) := by
  have hv := fresh_valid (x := x) D hi sgn
  obtain ⟨J, hj, -⟩ := P1342.joined_exists _ hp D.filling.2
  obtain rfl := hu J hj
  obtain ⟨S, hM, hS⟩ := P1340.capped_marked x hD hi hj
  have hb : J.interior.blue = (!D.blue ^^ D.blue) := by
    change true = _
    cases D.blue <;> rfl
  have hrel := fresh_related hM hS hb sgn
  have hloc := cap_located (P1118.joined_exact hj)
  have hv' := fresh_valid (x := (J.sample, localizedDiskSeeds x D J)) _ (P1118.joined_injective J) sgn
  have e : diskFreshTree D.filling.2 (localizedDiskSeeds x D J) P unit [] =
      .inr (callerNode (J.sample, localizedDiskSeeds x D J) (freshCaller (J.sample, localizedDiskSeeds x D J) J.interior true)
        (Encodable.encode ([] : S12.Address)) P unit) := by
    unfold diskFreshTree
    simp only [hj, descendCaller]
  rw [e]
  refine congrArg Sum.inr (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))
  · have hp' : 0 < J.interior.filling.1 := by rw [show J.interior.filling.1 = D.filling.1 from hrel.per]; exact hp
    show (if true = true ∧ 0 < D.filling.1 then sourceSeed x.2 D.key else (0 : ℝ)) =
      if true = true ∧ 0 < J.interior.filling.1 then sourceSeed (localizedDiskSeeds x D J) J.interior.key else 0
    rw [ite_eq_left ⟨rfl, hp⟩, ite_eq_left ⟨rfl, hp'⟩]
    exact (hM.seeds D J.interior hS hb hp).1
  · have h1 := congrArg List.length (hrel.steps hv hv' hD hloc)
    simp only [callerSteps, List.length_map] at h1
    show ENNReal.ofReal ((callerTrace x (freshCaller x D sgn)).length / F05.peelingTime P) = ENNReal.ofReal
      ((callerTrace (J.sample, localizedDiskSeeds x D J) (freshCaller (J.sample, localizedDiskSeeds x D J) J.interior sgn)).length /
        F05.peelingTime P)
    rw [h1]
  · exact P1340.related_path hrel hv hv' hD hloc P
  · exact (related_labels hrel hp 0 0 P unit unit).symm
end one

section chart
variable {c : FiniteChartCode} {b : Fin c.blocks} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

theorem fresh_signs (hr : c.Realized x P m) {i : ℕ} {d} (hd : blockEntry c b x P m i = some d) (hf : d.fresh = true) :
    (d.positive, callerDirection x.2.1 d) = (signedMode (cutSign c x P m (some b) i) (callerMode x.2.1 d)).2.1 := by
  have hmode : (callerMode x.2.1 d).2.1 = (d.positive, callerDirection x.2.1 d) := by
    unfold callerMode; rw [ite_eq_left (by simp [hf])]
  show _ = (cutSign c x P m (some b) i).getD (callerMode x.2.1 d).2.1
  rw [hmode]
  unfold blockEntry at hd
  split_ifs at hd with hi
  unfold cutSign
  simp only [hi, ite_false]
  dsimp only at hd
  cases hk : (blockDiskAt (actualBlockAtom c b x P m) i).2.1 with
  | true => simp
  | false =>
    simp only [hk, Bool.false_eq_true, ite_false] at hd ⊢
    obtain ⟨t, ht, hd⟩ := Option.bind_eq_some_iff.1 hd
    obtain ⟨q, hq, hd⟩ := Option.bind_eq_some_iff.1 hd
    unfold terminalEntry at hd
    obtain ⟨c', hc', hd⟩ := Option.bind_eq_some_iff.1 hd
    obtain ⟨D, hD, hd⟩ := Option.bind_eq_some_iff.1 hd
    split_ifs at hd with h3
    · obtain rfl := Option.some.inj hd
      simp only [ht, hq, Option.bind_eq_bind, Option.bind_some]
      unfold terminalSign
      split
      · rw [hc']; rfl
      · rfl
    · obtain rfl := Option.some.inj hd
      cases hf

/-- **Fresh entries at finite size.** -/
theorem finite_new (hx : x.2.2.2 = false) (hr : c.Realized x P m) (r : LocalReading c b) {i : ℕ}
    (hpos : ¬ (blockDisks (actualBlockAtom c b x P m)).length ≤ i → 0 < (blockDiskAt (actualBlockAtom c b x P m) i).1.1)
    (hf : ((finiteChartCut c x P m).2.1 (some b) i).1 = true) :
    New i (actualBlockPair c b x P m r).2 ((finiteChartCut c x P m).2.1 (some b) i) ((finiteChartCut c x P m).2.2 (some b) i) := by
  unfold New
  rw [P1340.payload_zero]
  change (signedMode _ (((blockEntry c b x P m i).map (callerMode x.2.1)).getD freshMode)).1 = true at hf
  change core ((((blockEntry c b x P m i).map (fun d => callerTree x.2.1 d P (pairAreaUnit P))).getD S12.emptyPrimary) []) = _ ∧
    ∀ v, ((((blockEntry c b x P m i).map (fun d => callerTree x.2.1 d P (pairAreaUnit P))).getD S12.emptyPrimary) []) = .inr v →
      _ = (signedMode _ (((blockEntry c b x P m i).map (callerMode x.2.1)).getD freshMode)).2.1
  have move : ∀ F G : S08.Filling, F = G → ∀ u, diskFreshTree F.2 u P (pairAreaUnit P) =
      diskFreshTree G.2 u P (pairAreaUnit P) := by
    rintro F G rfl u; rfl
  cases he : blockEntry c b x P m i with
  | none =>
    have h : diskFreshTree S03.pointDisk (actualBlockSeeds c b x P m i) P (pairAreaUnit P) =
        S12.emptyPrimary := by
      unfold diskFreshTree
      rw [P506.joinedDisk_zero]
    rw [move _ _ (P1340.entry_none hr he), h]
    exact ⟨rfl, fun v hv => by cases hv⟩
  | some d =>
    have hd : d.fresh = true := by
      rw [he] at hf
      cases h : d.fresh with
      | true => rfl
      | false => simp [signedMode, callerMode, h] at hf
    obtain ⟨h1, h2, h3, h4⟩ := P1340.entry_fresh hx hr he hd
    have hp : 0 < d.disk.filling.1 := by
      rw [← h4]
      refine hpos fun hi => ?_
      unfold blockEntry at he
      rw [ite_eq_left hi] at he; cases he
    rw [move _ _ h4]
    refine ⟨?_, fun v hv => ?_⟩
    · have := fresh_core x.2.1 h2.2 h2.1.1 hp d.positive P (pairAreaUnit P) (actualBlockSeeds c b x P m i) fun J hJ => by
        exact K20.seeds_disk h3 hJ
      rw [← h1] at this
      exact this
    · obtain rfl := Sum.inr.inj hv
      exact fresh_signs hr he hd
end chart

/-! ### The limit -/

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {c : FiniteChartCode} {b : Fin c.blocks}

def NewC (c : FiniteChartCode) (b : Fin c.blocks) (i : ℕ) : Set (BlockJoint c) :=
  {y | (y.2.2.2.1 (some b) i).1 = false} ∪
    {y | New i (y.2.1 b).2 (y.2.2.2.1 (some b) i) (y.2.2.2.2 (some b) i)}

theorem isClosed_signed : IsClosed {q : (Unit ⊕ S12.PrimaryNode) × EntryMode | ∀ v, q.1 = .inr v → (v.2.1, v.2.2.1) = q.2.2.1} := by
  let g : Unit ⊕ S12.PrimaryNode → Unit ⊕ (Bool × Bool) := Sum.map id fun v => (v.2.1, v.2.2.1)
  have hg : Continuous g := continuous_id.sumMap (by fun_prop)
  have e : {q : (Unit ⊕ S12.PrimaryNode) × EntryMode | ∀ v, q.1 = .inr v → (v.2.1, v.2.2.1) = q.2.2.1} =
      {q | g q.1 = .inl ()} ∪ {q | g q.1 = .inr q.2.2.1} := by
    ext ⟨x, e⟩
    cases x with
    | inl u => simp [g]
    | inr v =>
      constructor
      · intro h; exact .inr (congrArg Sum.inr (h v rfl))
      · rintro (h | h) w hw
        · cases h
        · obtain rfl := Sum.inr.inj hw; exact Sum.inr.inj h
  rw [e]
  refine IsClosed.union (isClosed_eq (hg.comp continuous_fst) continuous_const) (isClosed_eq (hg.comp continuous_fst) ?_)
  exact continuous_inr.comp (by fun_prop)

theorem isClosed_newC (i : ℕ) : IsClosed (NewC c b i) := by
  refine IsClosed.union ?_ (IsClosed.inter ?_ ?_)
  · have h : Continuous fun x : BlockJoint c => (x.2.2.2.1 (some b) i).1 := by fun_prop
    exact (isClosed_discrete {false}).preimage h
  · have hc : Continuous core := by unfold core; exact continuous_id.sumMap (by fun_prop)
    refine isClosed_eq (hc.comp (by fun_prop)) (hc.comp ?_)
    unfold payloadTree; fun_prop
  · exact isClosed_signed.preimage (f := fun y : BlockJoint c => (y.2.2.2.2 (some b) i [], y.2.2.2.1 (some b) i)) (by fun_prop)

theorem new_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {F : LocalReaders} {L : BlockLimits Ω}
    (hp : IsBlockExtraction p F L) (hm : ∀ j, Measurable (finiteJointAt p F c j)) (i : ℕ) :
    ∀ᵐ z ∂allChartMeasure p c, ((L.cut c z).2.1 (some b) i).1 = true →
      New i (L.actual c b z).2 ((L.cut c z).2.1 (some b) i) ((L.cut c z).2.2 (some b) i) := by
  have h := closed_limit (C := fun _ => NewC c b i) hp hm (fun _ => isClosed_newC i) (fun _ _ _ => le_rfl)
    fun bound => (fine_ae h1 h3 hp.1 c bound).mono fun z H => ⟨0, by
      filter_upwards [disk_pos (b := b) H.good H.dense H.neutral H.real i, H.real] with j hpos hr
      cases hmode : ((finiteJointAt p F c j z).2.2.2.1 (some b) i).1 with
      | false => exact .inl hmode
      | true => exact .inr (finite_new (H.bit j) hr (F j c b) hpos hmode)⟩
  filter_upwards [h] with z ⟨_, hz⟩ hmode
  refine hz.resolve_left fun h => ?_
  have h : ((L.cut c z).2.1 (some b) i).1 = false := h
  rw [hmode] at h; cases h

end CriticalFK.P1785
