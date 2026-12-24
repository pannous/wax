# Dogfood apps  

Small programs in [test/apps](https://github.com/pannous/wax/tree/main/test/apps) that use recent library modules the way an application would. Each runs as a plain program and prints exactly what its file in [test/apps/expected](https://github.com/pannous/wax/tree/main/test/apps/expected) holds; [test/wax/test_apps.sh](https://github.com/pannous/wax/blob/main/test/wax/test_apps.sh) runs them all.  

Each snippet below is the core step of an app. Its result was printed by running the lines before the last, then `print(…)` of the last line; texts print without quotes.  

## recipe_scaler: exact fractions  

[test/apps/recipe_scaler.wax](https://github.com/pannous/wax/blob/main/test/apps/recipe_scaler.wax) scales a recipe for 4 to 6 servings and to 1, and prints the amounts as mixed numbers in a table. It uses [[fractions|library-fractions]] and [[tables|library-tables]]. The amounts stay exact: 2 1/4 cups for 6 instead of 4 is 3 3/8, never 3.37499.  

```wax
use fractions
mixed_text(parse_fraction("2 1/4") * fraction(6, 4))
```
→ `3 3/8`  

## meeting_planner: free slots from busy intervals  

[test/apps/meeting_planner.wax](https://github.com/pannous/wax/blob/main/test/apps/meeting_planner.wax) merges three calendars' busy times (minutes since midnight), cuts them out of the working day 09:00–17:30 and lists the slots long enough for a 45 minute meeting. It uses [[intervals|library-intervals]].  

```wax
use intervals
busy = merge_intervals([extent(540, 600), extent(570, 660), extent(720, 840)])
subtract_intervals(extent(540, 1050), busy).map(e => text(e.lo) + "-" + text(e.hi))
```
→ `["660-720", "840-1050"]`  

## name_matcher: duplicate names typed differently  

[test/apps/name_matcher.wax](https://github.com/pannous/wax/blob/main/test/apps/name_matcher.wax) groups contacts that are the same person despite composed vs decomposed accents, the ﬁ ligature, full-width letters and ß vs SS. Its match key is `casefold(nfkc(name))`. It uses [[unicode|library-unicode]] and [[tables|library-tables]].  

```wax
use unicode
key(name) := casefold(nfkc(name))
[key("ﬁona Ｌｅｅ") == key("Fiona Lee"), key("Sofia Strauß") == key("sofia STRAUSS")]
```
→ `[yes, yes]`  

## comment_board: user text into HTML  

[test/apps/comment_board.wax](https://github.com/pannous/wax/blob/main/test/apps/comment_board.wax) renders user comments into an HTML list. Markup typed by users is escaped, and entities they typed decode exactly once. It uses `use html` ([lib/html.wax](https://github.com/pannous/wax/blob/main/lib/html.wax), numeric references and the common named ones): html_escape and html_unescape.  

```wax
use html
html_escape(html_unescape("<b>Tom &amp; Jerry</b> &copy;"))
```
→ `&lt;b&gt;Tom &amp; Jerry&lt;/b&gt; ©`  

Back to the [[library reference|library-reference]].  
