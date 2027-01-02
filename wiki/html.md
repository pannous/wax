# html  

A web page is markup written inside `html{…}`, or in a function typed html (`f() as html := b{"bold"}`); a tag-named  
key anywhere else is plain [[data]]: `x = {p: {c: 1}}; x` stays {p: {c: 1}}.  

```wax
html{ div{ h1{"Fruit"} p{ "Fresh " b{"pears"} " today" } } }
```

Run as a file, a program ending in `html{…}` opens it in a window; `wax dev page.wax` serves it with reloads and  
`wax build page.wax` makes an app that shows it. Runnable examples: the playground tour and `samples/web/html*.wax`.  

## Inline HTML  

HTML written where an expression starts reads as the same markup, with `{expr}` holes; it gets a warning, and  
`wax format` rewrites it as wax markup:  

```wax
use markup
n = 2
to_html(<b>n is {n}</b>)     // "<b>n is 2</b>"
```

It is read only at a `<` glued to a letter, at a line start or after `= ( [ { , : >`, `return`, `then` or `else`, and  
only when the element closes, so `a <b` stays a comparison. Fragments `<>…</>` and `{...spread}` are not read: write  
wax markup for them.  

## Page facts  

Keys on `html` go into the page's head:  

```wax
html{ lang: "en" title: "Shop" description: "Fresh fruit" meta: {author: "Ann"} body{ p{"hi"} } }
```

`title` becomes `<title>`, the others `<meta name=… content=…>`.  

## Lists of options  

A list inside `select{}` gives one option per item; a map gives value and label:  

```wax
html{ select{ aria-label: "fruit" ["a": "Apple", "p": "Pear"] } }
```

## Keys  

`on ESC { … }` runs once as that key goes down:  

```wax
on ESC { exit }
```

Inside `on key { … }` the bare word `key` is the key pressed, for a handler that branches on more than one key, and key names compare as words.  

Named keys: ESC, ENTER (RETURN), TAB, SPACE, BACKSPACE, UP, DOWN, LEFT, RIGHT, F1 … F12; letters stay texts  
(`key == "a"`). `held_key` is the key held now ("" for none), for drawing loops: `if held_key == LEFT { x -= 1 }`.  
A comparison with a word that names no key is a severe [[warning]].  

## Forms  

`on submit` inside a form gets its named fields as `event.fields`, a number field's value as a number; the page does  
not reload <!-- samples/web/form_submit.wax -->:  

```wax
guests = []
html{
	div{
		form{
			on submit { guests += [event.fields.name] }
			input{ name: "name" aria-label: "name" }
			button{ "Add" }
		}
		ul{ for guest in guests { li{ guest } } }
	}
}
```

A handler on a line of its own belongs to the element it stands in.  

## Elements by id  

An id in the program's markup is a name, as any node's name is in [[data]]: `who` is the element, `$who` its value <!-- samples/web/page_elements.wax -->:  

```wax
greeting = "Type a name"
html{
	div{
		input{ id: "who" }
		button{ on click { greeting = "Hello " + $who; who.focus() } "Greet" }
		p{ greeting }
	}
}
```

`$who` is the text typed into an input, textarea or select, the number of a number input, yes/no of a checkbox and  
the text of any other element; `$who = "Ann"` writes it. A kebab id is a name too: `user-name.focus()`, `$user-name`.  
An attribute takes plain words: `input{ type: email id: email }` is an email field named email, and  
`label{ for: email }` belongs to it. A word the attribute does not know is refused.  
`document` and `window` are the page's own. `element("user-name")` finds an element by a computed id or one the  
program doesn't create. An id that is also a variable, function or word the program uses is a compile-time error  
naming both; for a variable that follows a field, write `input{ bind: name }` instead. `$` means this only in wax  
code: markup text (`p{ "costs $5" }`) and single-quoted strings stay text. The older `$who.value`, `$who.focus()` and  
`$document.title` still work for one release, with a hint naming the new form. jQuery's `$('#who')` works with a hint too:  
`$who` is the value, `who` the element.  

## Components  

A component's lower-case plural is the list of its instances in page order, readable and writable from outside:  

```wax
def Counter(start) as html {
	count = start
	div{ button{ on click { count += 1 } "+" } p{ "n " + count } }
}
html{
	div{
		Counter(0)
		Counter(10)
		button{ on click { counters#1.count = 0 } "Reset the first" }
		p{ "sum " + sum(counters.each.count) }
	}
}
```

`key:` ties a row to its item, so that its state stays with the item when the list changes order:  

```wax
for item in items { div{ key: item, Counter(item) } }
```

## Animation  

Keyframes are CSS's own, in the style sheet; `leave:` plays an animation before an item is removed  
 <!-- samples/web/keyframes.wax -->:  

```wax
html{
	style{ "@keyframes pop": { from: { opacity: 0 } to: { opacity: 1 } } }
	ul{ li{ animation: pop 400ms leave: pop 400ms reverse "item" } }
}
```

## Warnings  

Markup that would render wrong is a [[warning]] with the near name as fix, not an error: an unknown element  
(`divv{…}`, fix `div`), an unknown attribute or event (`hreff`, `on clik`), an attribute value of the wrong kind,  
content HTML does not allow where it stands. The program's own components are fine; custom elements with a dash  
should be too. <!-- card dash-element -->  

## Routes  

`get "/path" { … }` answers a request; its body sets the status and headers <!-- samples/servers/route_headers.wax -->:  

```wax
get "/teapot" {
	status 418
	header "X-Wax" "brewed"
	"short and stout"
}
```

A `:name` part of the path is a parameter: the block reads its text as `it.name` or as `name`, and `:name:int` gives  
it as an int:  

```wax
get "/hello/:who" { "hello ${it.who}" }
get "/square/:n:int" { n * n }
```

`wax serve` serves the routes, `wax deploy` gives them an https address of their own.  

`serve folder("map")` or `serve ./map` serves the files of a folder; the program's own routes come first:  

```wax
get "/hello" { "hi" }
serve ./map
```

`/` shows the folder's `index.html`. Nothing outside the folder can be reached, and names that start with a dot are never served.  

A handler inside a tag may follow a comma: `button{ "+1", on click { count += 1 } }`.  

A key pressed inside an element is its event of the key's name: `input{ on enter { greeting = "Hello " + $who } id: "who" }` runs when Enter is pressed in the field, `on escape {…}` on Escape.  
