/- A list of texts searched. -/
import levels_lists
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000

set_option maxHeartbeats 2000000 in
theorem search_texts : Searches (key% "index_where (list<text>, (text) -> bool) -> position") := by searches "text" count_texts pick_text
theorem any_text {α : Type} {items : List α} {value : α → Value} {list : Value} {state : State} {test : String} {held : List (String × Value)} (fits : α → Bool) (there : Items state.objects (items.map value) list)
    (answers : Answers state items value test held fun item => .truth (fits item)) (post : Post) :
    Calls exported (key% "any (list<text>, (text) -> bool) -> bool") [list, .function test held] state post ↔ post (.value (.truth (items.any fits))) state := by any_is search_texts
end Language.Kernel
