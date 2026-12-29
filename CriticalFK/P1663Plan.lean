import CriticalFK.P1663Read

/-! P1663: PLAN of `P967.Gap3` (sizes of the nodes of a query). Everything between the three gaps is proved: one step of an entry
with an independent list (`P1663One`, `P1663Step`), the mean over the first target (`P1663Mean`), the induction over the address
(`P1663Induct`), the possible targets of the queries (`P1663Aims`), the reading of the records and small perimeters (`P1663Read`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1663
open I01 P967

/-- ONE STEP OF AN ENTRY WITH A FIXED LIST, exact and finite. Hints are in `P1193Plan`. -/
def Gap1 : Prop := P1193.FiniteBranch

/-- A QUERY IS AN ENTRY WITH A UNIFORM LIST, exact and finite. For a disk of perimeter k ≥ 2 the paths of the query
number q (`P967.diskTree`: fixed source, window) have at most the law of the paths of `P564.entryTree` with an independent list
which is uniform on the slots of the window, counted from the source; and so has a fresh entry with the list on all slots. The
measure of B is an upper bound only, so nothing has to be shown where `joinedDisk` fails (null set). Route: (1) the disk rerooted at
the source has the same law: `P651.boltzmann_reroot`, `RootsFree_of`, `P1340Root.capped_marked`, `EmbeddedDisk.rerootAt`. (2) the
tree is unchanged by it, the seeds are renamed by an injective map of keys: `P1118Keys`, `P348.infinitePi_reindex`, `P843Replay`,
`P659` (disks across a rerooting). (3) the root reads the list of target seeds of its key; only the entries inside of the window are
read (`FanCaller.target`: first eligible one), so the thinned list may be used: `P841`; it is iid uniform on `aims k q`. An
inherited caller reads the list through the relative order and positions only, as `slotMode` does. The slot 0 is the source and
is never a target, on both sides. The areas are not compared, only `paths`. -/
def Gap2 : Prop := QueryIsEntry

/-- ONE STEP OF THE WALK, no trees: only `S08.peelingSequenceLaw`. From a split which is not pinched, with prob.
at least 1 - η the disk of rank i (`P909.pick`) is there, has perimeter between ρ' k and k / ρ', is larger than the last survivor plus 2, and
keeps none of the slots of the two intervals or a wide set of them. Suppose not: a sequence of splits b_n, ends A_n, B_n with
failure > η for ρ' = 1/n, perimeter → ∞; pass to limits of b_n / k_n in (0,1)² and of the ends (compactness), then use the coupling
of the walk with `S07.cornerLaw` for deterministic splits: `P483Mix.mixed`, `S08.L5_10` (`P163.L5_10_of`). In the limit there are
infinitely many jumps, so i+1 disks above ε k (`P662.FanJumpSizes_of`, `P1230Rank.pick_eq`, `P1230Rank.sizes`); the survivor is
o(k) (`P483.TailSmall_of`, `P907Tail`); size at most k / ρ': `P483.exists_square`, `P483.dip_sum`. The end of an
interval is at a fixed height different from the target, so by `P1230.corner_sep` the limit path keeps a distance from it and
jumps over it: `P1230.swallow_of_sep`, `P1230.land_ne`, `P1230Low.kept_near`. Hence each kept part is empty or long; the slots
of a detached disk are an interval of the side in reverse order (`P1193.childSpot`), so two arcs stay two arcs. A face step keeps
nothing. -/
def Gap3 : Prop := StepEstimate

/-- The plan. -/
theorem Gap3_plan (h1 : CriticalFK.P1663.Gap1) (h2 : CriticalFK.P1663.Gap2) (h3 : CriticalFK.P1663.Gap3) : CriticalFK.P967.Gap3 := by
  intro k a η hη
  obtain ⟨N, ρ₀, hρ₀, K₀, hK₀⟩ := seen_aims k
  obtain ⟨ρ, hρ, K₁, hK₁⟩ := claim_all N h1 h2 h3 a ρ₀ η hρ₀ hη
  let K := max (max K₀ K₁) 2
  let L₀ := ⌈1 / ρ⌉₊ + 2
  have hL₀ : 1 ≤ ρ * L₀ := by
    have h4 : 1 / ρ ≤ L₀ := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right _ 2)
    rwa [div_le_iff₀' hρ] at h4
  have large : ∀ n, K ≤ n → S48.fanLaw n (Bad k a n 0 L₀) ≤ η := by
    intro n hn
    have n0 : K₀ ≤ n := le_of_max_le_left (le_of_max_le_left hn)
    have n1 : K₁ ≤ n := le_of_max_le_right (le_of_max_le_left hn)
    have n2 : 2 ≤ n := le_of_max_le_right hn
    by_cases hpos : ∃ t ∈ aims n k, 0 < t
    · obtain ⟨E, hE, hEW⟩ := hK₀ n n0
      have hsub : aims n k ⊆ Iio n := fun t ht => by
        cases k with
        | zero => exact ht
        | succ j => exact ht.1
      have hne : (aims n k).Nonempty := hpos.imp fun _ h => h.1
      have hEn : E.Nonempty := by
        obtain ⟨t, ht, ht0⟩ := hpos
        exact ⟨t, (hEW t ht0 (hsub ht)).1 ht⟩
      calc S48.fanLaw n (Bad k a n 0 L₀) ≤
          S48.fanLaw n {x | paths (diskTree x.1 x.2 2 (pairAreaUnit 2) k) ∈ {T | ¬ Sound ρ n T a}} := by
            refine measure_mono fun x hx hs => ?_
            obtain ⟨g1, g2⟩ := sound_good hs 0
            rcases hx with hx | ⟨t, r, hr, hx⟩
            · exact g1 hx
            · obtain ⟨g3, g4⟩ := g2 t r hr
              have hρL : ∀ y : ℕ, ρ * r.1.perimeter ≤ y → ¬ L₀ * y < r.1.perimeter := fun y hy hlt => by
                have h5 : (L₀ * y : ℝ) < r.1.perimeter := by exact_mod_cast hlt
                have h6 : (0:ℝ) ≤ y := Nat.cast_nonneg y
                nlinarith
              rcases hx with hx | ⟨-, s, hx⟩
              · exact hρL (n+1) (by push_cast; linarith) hx
              · exact hρL (r.1.get s + 1) (by push_cast; exact g4 s) hx
        _ ≤ entryPaths n (aims n k) {T | ¬ Sound ρ n T a} := (h2 n n2 _ (sound_measurable ρ n a).compl).1 k hpos
        _ = loss ρ n (ProbabilityTheory.uniformOn (aims n k)) a [] := entryPaths_loss hsub hne ρ a
        _ ≤ η := (hK₁ n n1).1 E _ [] ⟨hE, hEn⟩ (uniform_flat hsub hne hEW) (by simp)
    · push Not at hpos
      have h5 : ∀ᵐ x ∂S48.fanLaw n, x ∉ Bad k a n 0 L₀ := by
        filter_upwards [P658.fanLaw_perimeter n] with x hx
        exact no_aim n2 (fun t ht => Nat.le_zero.1 (hpos t ht)) hx a 0 (by simp only [L₀]; omega)
      have h6 : S48.fanLaw n (Bad k a n 0 L₀) = 0 := by simpa [ae_iff] using h5
      rw [h6]; exact zero_le
  -- finitely many small perimeters
  choose M hM using fun n => small_one k a n hη
  let S := ∑ n ∈ Finset.range K, M n
  refine ⟨S, L₀ + S, fun n => ?_⟩
  change S48.fanLaw n (Bad k a n S (L₀ + S)) ≤ η
  rcases lt_or_ge n K with hn | hn
  · have h5 : M n ≤ S := Finset.single_le_sum (f := M) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hn)
    exact (measure_mono (bad_mono h5 (h5.trans (Nat.le_add_left _ _)))).trans (hM n)
  · exact (measure_mono (bad_mono (Nat.zero_le _) (Nat.le_add_right _ _))).trans (large n hn)

#print axioms Gap3_plan
end CriticalFK.P1663
