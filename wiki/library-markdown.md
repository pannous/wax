# Markdown  

Markdown to HTML in CommonMark's output form: headings, emphasis, code, links and images, quotes, lists, rules, GFM tables and strikethrough.  

```wax
use markdown
```

## Examples  

Each result was printed by running `use <module>`, the lines before the last, then `print(…)` of the last line; texts print without quotes.  

```wax
markdown_html "# Title\n\nSome *emphasis* and `code`."
```
→  
```
<h1>Title</h1>
<p>Some <em>emphasis</em> and <code>code</code>.</p>
```

```wax
markdown_html "- one\n- two"
```
→  
```
<ul>
<li>one</li>
<li>two</li>
</ul>
```

```wax
markdown_html "| a | b |\n|---|--:|\n| 1 | 2 |"
```
→  
```
<table>
<thead>
<tr>
<th>a</th>
<th align="right">b</th>
</tr>
</thead>
<tbody>
<tr>
<td>1</td>
<td align="right">2</td>
</tr>
</tbody>
</table>
```

Source: [lib/markdown.wax](https://github.com/pannous/wax/blob/main/lib/markdown.wax). Back to the [[library reference|library-reference]].  
