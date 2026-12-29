import CriticalFK.P2048Ring
import CriticalFK.P2048Near

/-! P2048: the rule for the ring around the disk number e, at one size: it is the rule of `P2046` for the places `ringAt`. Each triangle of the ring gets the balls of the next rim side
of the disk inside. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2048
open I01 P1856 P2046 P2138

/-- Every side of the filling gets a ball. -/
def Complete (h : Table) (g : Guide) (F : S08.Filling) (u : Seeds) : Prop :=
  ∀ n, n < (diskDarts F.2).length → ∃ B ∈ ballsOf h, Ruled h g F u n B

theorem complete_measurable (h : Table) (g : Guide) (F : S08.Filling) : Measurable fun u : Seeds => Complete h g F u :=
  .forall fun n => .imp measurable_const (.exists fun B => .and measurable_const (ruled_measurable h g F n B))

/-- The same for the disk number e of a raw block; its perimeter is positive. -/
def CompleteAt (e : ℕ) (t : Hint) (v : Data × BlockSeeds) : Prop :=
  match t, fillAt v.1 e with
  | some (h,g), some F => 0 < F.1 ∧ Complete h g F (v.2 e)
  | none, some _ => False
  | _, none => True

theorem completeAt_measurable (e : ℕ) (t : Hint) : Measurable (CompleteAt e t) := by
  refine measurable_from_prod_countable_right fun d => ?_
  unfold CompleteAt
  dsimp only
  rcases t with _ | ⟨h, g⟩ <;> cases fillAt d e with
  | none => exact measurable_const
  | some F => first | exact measurable_const | exact .and measurable_const ((complete_measurable h g F).comp (measurable_pi_apply e))

/-- What the rule must do at one size. -/
def Ok (e : ℕ) (t : Hint) (S : Scene) (U : BlockSeeds) : Prop :=
  S.real.sample.2.2.2 = false ∧ CompleteAt e t (rawOf S U) ∧ ∀ q ∈ ruleOf (fillAt S.data e) (ringAt S.data e) (U e) t, Holds S q

theorem fill_eq {S : Scene} (hF : S.Fit) (e : ℕ) : fillAt S.data e = (diskOf S e).map (·.filling) := (reads S hF hF.1.2 e).1

/-- **One size, a table.** -/
theorem one_table {S : Scene} (hF : S.Fit) {e : ℕ} {h : Table} {g : Guide} {U : BlockSeeds} (hU : U e = tapeOf S e) (hpos : ∀ B ∈ ballsOf h, 0 < B.2.2)
    (hd : ∀ d, entryOf S e = some d → Copies S d ∧ Follows h g S d ∧ CoveredAll h S d ∧ RightRing h S d) : Ok e (some (h,g)) S U := by
  have hb := hF.1.2
  have h1 := fill_eq hF e
  cases hD : diskOf S e with
  | none =>
    rw [hD] at h1
    refine ⟨hb, ?_, fun q hq => ?_⟩
    · unfold CompleteAt; simp only [h1, Option.map_none]
    · rw [h1] at hq; simp [ruleOf] at hq
  | some D =>
    rw [hD] at h1
    obtain ⟨d, hd'⟩ := entry_of_disk hD hF.2
    obtain ⟨a1, a2, ⟨a3, a4⟩, a5⟩ := hd d hd'
    obtain ⟨hg, hDd⟩ := disk_of_entry hb hF.2 hd'
    obtain rfl : D = d.disk := Option.some.inj (hD.symm.trans hDd)
    obtain ⟨J, hJ, hJE⟩ := P1342.joined_exists _ a3 d.disk.filling.2
    have hUe : U e = localizedDiskSeeds S.real.sample.2.1 d.disk J := hU.trans (seeds_of_disk hD hJ)
    have key : ∀ α B, CapGives J (U e) (modeOf g) h (J.interior.dart α) B ↔ Gives S.real.sample.2.1 h d (d.disk.dart α) B := fun α B => by
      rw [hUe]; exact (a2 a3 J hJ _ B).trans (a1 a3 J hJ h α B)
    have h5 : fillAt S.data e = some d.disk.filling := h1
    refine ⟨hb, ?_, fun q hq => ?_⟩
    · unfold CompleteAt
      simp only [h5]
      refine ⟨a3, fun n hn => ?_⟩
      have hα : (diskDarts d.disk.filling.2)[n]? = some (diskDarts d.disk.filling.2)[n] := List.getElem?_eq_getElem hn
      obtain ⟨B, hB⟩ := a4 _ (side_mem d.disk (diskDarts d.disk.filling.2)[n])
      exact ⟨B, at_mem hB.choose_spec, J, hJ, _, (side_place (D := d.disk) (E := J.interior) rfl).2 ⟨_, hα, rfl⟩, (key _ B).2 hB⟩
    · obtain ⟨F, hFe, n', hq1, B, hB, ⟨J', hJ', s, hs, hgB⟩, hq2⟩ := rule_mem.1 hq
      obtain rfl : d.disk.filling = F := Option.some.inj (h5.symm.trans hFe)
      obtain rfl := Option.some.inj (hJ.symm.trans hJ')
      refine ⟨by rw [hq2]; change (0:ℚ) < 4 * B.2.2; linarith [hpos B hB], fun b => ?_⟩
      unfold Scene.spot
      cases hf : S.flag (q.1.1,q.1.2,b) with
      | none => simp
      | some u =>
        rw [flag_half] at hf
        obtain ⟨t, ht, hu⟩ := Option.map_eq_some_iff.1 hf
        obtain ⟨D', s', g1, g2, g3⟩ := (ring_read hF e).1 _ hq1 t ht
        obtain rfl : d.disk = D' := Option.some.inj (hD.symm.trans g1)
        obtain ⟨α, hα, h7⟩ := (side_place (D := d.disk) (E := d.disk) rfl).1 g2
        obtain ⟨α', hα', h8⟩ := (side_place (D := d.disk) (E := J.interior) rfl).1 hs
        obtain rfl := Option.some.inj (hα.symm.trans hα')
        have h9 : Gives S.real.sample.2.1 h d s' B := h7 ▸ (key α B).1 (h8 ▸ hgB)
        have hr' : (2 * B.2.2 : ℝ) = (q.2.2.2 : ℝ) / 2 := by rw [hq2]; simp only [grow]; push_cast; ring
        have hc' : rationalCenter q.2 = rationalCenter B := by rw [hq2]; rfl
        rw [← hr', hc', Option.map_some, Option.getD_some]
        refine subset_trans ?_ (a5 s' B h9 t g3)
        cases b
        · simp only [Bool.false_eq_true, ite_false] at hu; subst hu; exact subset_union_left
        · simp only [ite_true] at hu; subst hu; exact subset_union_right

/-- **One size, no entry.** -/
theorem one_none {S : Scene} (hF : S.Fit) {e : ℕ} {U : BlockSeeds} (hd : entryOf S e = none) : Ok e none S U := by
  refine ⟨hF.1.2, ?_, fun q hq => by simp [ruleOf] at hq⟩
  have h1 := fill_eq hF e
  cases hD : diskOf S e with
  | none => rw [hD] at h1; unfold CompleteAt; simp only [h1, Option.map_none]
  | some D =>
    obtain ⟨d, hd'⟩ := entry_of_disk hD hF.2
    exact absurd (hd.symm.trans hd') (by simp)

/-- **The places found by the rule.** -/
theorem located_of {S : Scene} (hF : S.Fit) {e : ℕ} {t : Hint} {U : BlockSeeds} {η : ℝ}
    (hη : ∀ h g, t = some (h,g) → ∀ B ∈ ballsOf h, (4 * B.2.2 : ℝ) ≤ η) (ho : Ok e t S U) (Z : Set ℂ) :
    S.Located η Z (OnRing e S) (ruleOf (fillAt S.data e) (ringAt S.data e) (U e) t) := by
  obtain ⟨-, h1, h2⟩ := ho
  refine ⟨fun q hq b => ((h2 q hq).2 b).trans (Metric.closedBall_subset_ball ?_), fun i n hQ hN => ?_⟩
  · have : (0 : ℝ) < q.2.2.2 := by exact_mod_cast (h2 q hq).1
    linarith
  obtain ⟨b, hN⟩ := hN
  have hs : ∃ u, S.flag (i,n,b) = some u := by
    cases hf : S.flag (i,n,b) with
    | some u => exact ⟨u, rfl⟩
    | none => simp [Scene.Near, Scene.spot, hf] at hN
  obtain ⟨u, hu⟩ := hs
  rw [flag_half] at hu
  obtain ⟨t', ht, -⟩ := Option.map_eq_some_iff.1 hu
  obtain ⟨D, hD, hn⟩ := (ring_read hF e).2 i n t' hQ ht
  have hfill : fillAt S.data e = some D.filling := by rw [fill_eq hF, hD]; rfl
  rcases t with _ | ⟨h, g⟩
  · unfold CompleteAt at h1; simp only [hfill] at h1
  unfold CompleteAt at h1
  simp only [hfill] at h1
  obtain ⟨hper, h1⟩ := h1
  obtain ⟨n', hn⟩ := hn hper
  obtain ⟨D', s', g1, g2, -⟩ := (ring_read hF e).1 _ hn t' ht
  obtain rfl : D = D' := Option.some.inj (hD.symm.trans g1)
  obtain ⟨B, hB, hB'⟩ := h1 n' (by rw [← sides_length]; exact (List.getElem?_eq_some_iff.1 g2).1)
  refine ⟨((i,n),grow B), rule_mem.2 ⟨_, hfill, n', hn, B, hB, hB', rfl⟩, rfl, ?_⟩
  have := hη h g rfl B hB
  simp only [grow]; push_cast; exact this

end CriticalFK.P2048
#print axioms CriticalFK.P2048.one_table
#print axioms CriticalFK.P2048.located_of
