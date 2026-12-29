import CriticalFK.P221DepthGate
import CriticalFK.P221RawRoot
import CriticalFK.P220Separator

/-! A wall side is entered through its own vertex. Same-parity disjointness
and opposite-parity noncrossing are both needed for this assertion. -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10 S11

theorem wall_inside_sameParity {S : WallSystem} (hS : P220.Planar S)
    {base i : ℕ} {W : S10.Wall} (hbase : S base = some W) {s : Side}
    (hi : (wallTrace S i ∩ W.side s).Nonempty) (hp : i % 2 = base % 2) :
    wallTrace S i ⊆ W.side s := by
  have hW := hS.valid base W hbase
  have ht : wallTrace S base = W.loop.trace := by simp [wallTrace, hbase]
  have hne : i ≠ base := by
    rintro rfl
    obtain ⟨x, hx, hxU⟩ := hi
    exact disjoint_left.mp (P202.side_disj hW s) hxU (ht ▸ hx)
  have hdis : Disjoint (wallTrace S i) W.loop.trace :=
    disjoint_left.mpr fun x hx hxW => hne (hS.uniq i base x hp hx (ht.symm ▸ hxW))
  obtain ⟨x, hxi, hxU⟩ := hi
  obtain ⟨V, hV, htr⟩ := P220.wallTrace_some hxi
  have hc : IsPreconnected (wallTrace S i) := by
    rw [htr]
    exact (P202.trace_connected (hS.valid i V hV)).isPreconnected
  exact P202.sub_side hW hc hdis ⟨x, hxi, hxU⟩

theorem wall_inside_closure {S : WallSystem} (hS : P220.Planar S)
    {base i : ℕ} {W : S10.Wall} (hbase : S base = some W) {s : Side}
    (hi : (wallTrace S i ∩ W.side s).Nonempty) :
    wallTrace S i ⊆ closure (W.side s) := by
  by_cases hp : i % 2 = base % 2
  · exact (wall_inside_sameParity hS hbase hi hp).trans subset_closure
  · obtain ⟨x, hxi, hxU⟩ := hi
    obtain ⟨V, hV, htr⟩ := P220.wallTrace_some hxi
    rw [htr]
    exact noCrossing_into_side (hS.valid base W hbase)
      (hS.cross i base V W hV hbase hp) ⟨x, htr ▸ hxi, hxU⟩

theorem wall_side_gate {S : WallSystem} (hS : P220.Planar S)
    {base i j : ℕ} {W : S10.Wall} (hbase : S base = some W) {s : Side}
    (hi : (wallTrace S i ∩ W.side s).Nonempty)
    (hj : ¬ (wallTrace S j ∩ W.side s).Nonempty)
    (hc : (wallTrace S i ∩ wallTrace S j).Nonempty) : j = base := by
  obtain ⟨y, hyi, hyj⟩ := hc
  by_cases hp : i % 2 = base % 2
  · exact False.elim (hj ⟨y, hyj, wall_inside_sameParity hS hbase hi hp hyi⟩)
  by_cases hpj : j % 2 = base % 2
  · have hy := wall_inside_closure hS hbase hi hyi
    rw [(P209.sides (hS.valid base W hbase) s).closureA] at hy
    rcases hy with hy | hy
    · exact False.elim (hj ⟨y, hyj, hy⟩)
    · exact hS.uniq j base y hpj hyj (by simpa [wallTrace, hbase] using hy)
  · have he : i = j := hS.uniq i j y (by omega) hyi hyj
    exact False.elim (hj (he ▸ hi))

theorem graphDepth_add_in_side {d : DepthReader} (hd : IsGraphDepth d)
    {S : WallSystem} (hS : P220.Planar S) {root base i : ℕ} {W : S10.Wall}
    (hbase : S base = some W) {s : Side} (hr : (wallTrace S root).Nonempty)
    (hrout : Disjoint (wallTrace S root) (W.side s))
    (hi : (wallTrace S i ∩ W.side s).Nonempty) :
    d S root i = d S root base + d S base i := by
  have hb : (wallTrace S base).Nonempty := by
    simpa [wallTrace, hbase] using (P202.trace_connected (hS.valid base W hbase)).nonempty
  apply graphDepth_add_of_gate hd S root base
    (fun j => (wallTrace S j ∩ W.side s).Nonempty) hr hb
  · rintro ⟨x, hx, hxU⟩
    exact disjoint_left.mp hrout hx hxU
  · rintro ⟨x, hx, hxU⟩
    exact disjoint_left.mp (P202.side_disj (hS.valid base W hbase) s)
      hxU (by simpa [wallTrace, hbase] using hx)
  · exact fun _ _ h₁ h₂ h₃ => wall_side_gate hS hbase h₁ h₂ h₃
  · exact hi

end CriticalFK.P221
