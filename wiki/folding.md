# folding  

See [[broadcasting]]; after `use haskell`, `total := fold +` is a function that adds up a list.  
`xs.reduce(f)` combines the items of a list from the first on: `[1, 2, 3].reduce((a, b) => a + b)` is 6; an empty list has no first item and fails.  

<!-- hidden, a broken sketch:  
fold list binary_operator default := fold list++ binary_operator(default,list#1)  

// list FROM index, e.g. [1,2,3]>>1 == [2, 3]  
// list FROM index, e.g. [1,2,3]++ == [2, 3]  
-->  
