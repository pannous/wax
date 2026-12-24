# Purpose  

Programs are read by people and by agents. Both are served best by the same thing: high semantic density, but not  
maximum syntactic density. Code should state what it means with little redundancy and strong locality, and leave out  
what only the implementation needs (allocation, copying, ownership, memory layout); the compiler finds an  
implementation for the semantics it is told. Some redundancy stays useful: descriptive names, types and named steps  
catch mistakes close to where they happen.  

Common semantic concepts deserve syntax proportional to their conceptual complexity, not their implementation  
complexity. See [[Perfect]] and [[guiding-principles]].  

<!-- the full essay: wax's notes/purpose.md -->  
