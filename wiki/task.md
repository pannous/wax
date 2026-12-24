A task object holds the state of [[async]] function calls. Very similar to c# and java [[thread]]s, slightly similar to javascripts broken promises.  

```wasp
download(url) := { sleep 100ms; url }
job = go download("https://example.com")
job.stop
```

<!-- `go f(x)` and `go xs.map(f)`, a task of a call without braces, are not yet: write `go { download("https://example.com") }`.  
Until wax runs tasks on threads, a task runs when it is awaited ([lib/tasks.wax](https://github.com/pannous/wax/blob/main/lib/tasks.wax)). -->  

Tasks created with the `go` keywords are automatically started by default.  
`await job` waits for its value; a task can also stop, pause, cancel, resume and finish.  
`go xs.map(f)` maps in a task: `xs = go [1, 2, 3].map(x => x * 2); await xs` is [2 4 6].  

Two calls that do not depend on each other each become a task: `a = go f(x); b = go g(y); await a + await b`.  

A task is typed and from the developers perspective acts just as its type when passed as argument or when assigned:  

```text
# … stands for the rest
content = go download url
content2 = go download url2
print parse content
...
```

what happens under the hood is that the execution of parse and print is delayed until the download finished.  
It is however NOT delayed by the second download.  

[[Todo]]: what to do if the type contains functions or properties conflicting with the chimeric task object, such as `stop` `pause` etc. At the minimum a compiler warning: "please disambiguate..."  



