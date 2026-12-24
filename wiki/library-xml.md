# XML  

A non-validating XML 1.0 reader into elements (an Element: name, attributes, children, text; a text piece is an element without a name), ElementTree-like path queries (xml_find, xml_find_all), xml_text and a writer that round-trips.  

```wax
use xml
```

## Examples  

Each result was printed by running `use <module>`, the lines before the last, then `print(…)` of the last line; texts print without quotes.  

```wax
xml_text(xml_find(parse_xml("<feed><entry><title>Hello</title></entry><entry><title>World</title></entry></feed>"), "entry/title")!)
```
→ `Hello`  

```wax
xml_find_all(parse_xml("<feed><entry id='1'/><entry id='2'/></feed>"), "entry").map(e => e.attributes["id"])
```
→ `['1', '2']`  

```wax
to_xml(parse_xml("<a x=\"1\"><b>t &amp; u</b></a>"))
```
→ `<a x="1"><b>t &amp; u</b></a>`  

Source: [lib/xml.wax](https://github.com/pannous/wax/blob/main/lib/xml.wax). Back to the [[library reference|library-reference]].  
