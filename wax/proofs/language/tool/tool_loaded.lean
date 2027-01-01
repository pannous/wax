/- `wax verify` as it is loaded: its instantiation and its start, in the store that has the library it is linked with. -/
import tool_whole
namespace Language.Wasm
open _root_.Wasm
variable [Hosted]
set_option linter.unusedSectionVars false
set_option maxRecDepth 1000000
variable (given : Nat → funcinst)
/-- Of the host's functions the tool takes these, behind those the library takes. -/
noncomputable def TOOL_GIVEN : Nat := (funcsxa tool.remains.given).length
noncomputable def tool_beginner : func := (tool.whole.start_.bind fun start => tool.whole.funcs[start.funcidx_.toNat - TOOL_GIVEN]?).getD ⟨0, [], []⟩
/-- The library's table with the tool's functions behind its own. -/
noncomputable def with_tool (table : tableinst) : tableinst :=
  let refs := tool.remains.segments.headD []
  ⟨{ table.TYPE with lim := { table.TYPE.lim with min := UInt64.ofNat (table.REFS.size + refs.length) } }, table.REFS ++ refs.toArray⟩
noncomputable def tables_grown : Array tableinst := ((library_left given).1.TABLES[0]?).elim #[] fun table => (library_left given).1.TABLES.set! 0 (with_tool table)
/-- The store once the tool is loaded, and its instance there. -/
noncomputable abbrev tool_unseen : Unseen := unseen_of (library_left given).1 tool.whole tool.remains.given
noncomputable abbrev tool_left : store × moduleinst :=
  ((tool_unseen given).store { (library_left given).1 with TABLES := tables_grown given } tool.whole tool.remains, (tool_unseen given).module (library_left given).1 tool.whole tool.remains.given)
theorem tool_places : tool.whole.funcs.all (fun f => decide (f.typeidx_.toNat < (written_types tool.whole.types).length)) = true := by computed
theorem tool_first : (tool.whole.globals.map (·.init)).mapM initial = some tool.remains.first := by computed
/-- The address the tool's own functions stand from. -/
noncomputable def TOOL_FROM : Nat := HOSTED + library.whole.funcs.length
theorem tool_pointed : pointed_at (funcsxa tool.remains.given) tool.whole.funcs.length TOOL_FROM = referred (functions_known (library_left given).1 tool.whole tool.remains.given) := pointed_at_is rfl ((functions_counted.trans (congrArg (· + _) (by simp [library_host, hosted]))).symm)
theorem tool_segments : ((tool.whole.elems.map (·.init)).mapM fun es => es.mapM (referred (functions_known (library_left given).1 tool.whole tool.remains.given))) = some tool.remains.segments := by
  rw [← tool_pointed]; computed
theorem tool_exports (unseen : Unseen) : (allocexports (unseen.bare (library_left given).1 tool.whole tool.remains.given) tool.whole.exports).isSome = true := by computed
/-- The parts of the tool's start that make room for its functions in the library's table. -/
theorem tool_tabling : ∃ r n x b y brings, tool_beginner.body.take TABLING = [.REF_NULL r, .CONST (.I32 n), .TABLE_GROW x, .GLOBAL_SET b, .GLOBAL_GET b, .CONST (.I32 0), .CONST (.I32 n), .TABLE_INIT x y] ∧ (tablesxa tool.remains.given)[x.toNat]? = some 0 ∧
    tool.remains.segments[y.toNat]? = some brings := ⟨_, _, _, _, _, _, rfl, rfl, rfl⟩
/-- The library's table is there, of so many functions. -/
theorem table_there : ∃ type refs, (library_left given).1.TABLES[0]? = some ⟨type, refs⟩ ∧ tables_grown given = (library_left given).1.TABLES.set! 0 ⟨{ type with lim := { type.lim with min := UInt64.ofNat (refs.size + (tool.remains.segments.headD []).length) } }, refs ++ (tool.remains.segments.headD []).toArray⟩ ∧
    refs.size = library.whole.elems.head?.elim 0 (·.init.length) := ⟨_, _, rfl, rfl, by computed⟩
theorem tool_tabled (unseen : Unseen) : begin_ (written_types tool.whole.types) (unseen.module (library_left given).1 tool.whole tool.remains.given) (unseen.store (library_left given).1 tool.whole (tool.remains.before tool.whole)) (tool_beginner.body.take TABLING) =
    some (unseen.store { (library_left given).1 with TABLES := tables_grown given } tool.whole tool.remains.tabled, []) := by
  obtain ⟨type, refs, there, grown, size⟩ := table_there given
  refine Eq.trans (table_begun (brings := tool.remains.segments.headD []) (address := 0) rfl there rfl (by computed) ⟨of_decide_eq_true (by computed), of_decide_eq_true (by computed)⟩ (by rw [size]; exact of_decide_eq_true (by computed)) (by computed) (by computed) (by computed)) ?_
  rw [grown, size]
  refine congrArg (fun left => some (Unseen.store _ _ _ left, [])) ?_
  computed
theorem tool_follows : (followed (placed (written_types tool.whole.types)) (placed (tool.segments.map Segment.size)) (globalsxa tool.remains.given).length tool.whole.globals.length (tool_beginner.body.drop TABLING) [] library.remains.structs.length [] library.remains.arrays.length [] []).bind
    (trace_ended tool.remains.tabled.values) = some (tool.remains.structs, tool.remains.arrays, tool.remains.values) := by computed
theorem tool_left_is : leaves (library_left given).1 tool.whole tool.remains.given = some ((tool_left given).1, (tool_left given).2) :=
  leaves_traced (f := tool_beginner) (tabled := tool.remains.tabled) (sources := placed (written_types tool.whole.types)) (lengths := placed (tool.segments.map Segment.size)) tool_types tool_places tool_first (by computed) (tool_segments given) (tool_exports given) (by computed)
    (of_decide_eq_true (by computed)) (tool_tabled given) (fun _ => by simp only [placed, Index.at_is]) (fun _ => by simp only [placed, Index.at_is]; exact congrArg (·[_]?) (segments_sized tool.segments).symm) rfl rfl ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ (by computed) (by computed)
    ((show _ = _ by
      rw [show (library_left given).1.STRUCTS.size = library.remains.structs.length by computed, show (library_left given).1.ARRAYS.size = library.remains.arrays.length by computed]).trans tool_follows)
rests_on tool_left_is
theorem tool_installs : Installation (tool_left given).1 (tool_left given).2 tool.whole TOOL_GIVEN := leaves_installs (tool_left_is given) tool_types
end Language.Wasm
