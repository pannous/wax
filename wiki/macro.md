Custom [[precedence]] of custom [[operators]] is a [[first class citizen]] and key [feature](features) of  
the [Wax](Home) programming language. It makes many macros unnecessary and instead allows building elegant code from  
first [[principles]].  

<!-- TODO: Check if we have anything other similar to macros and refine this article  -->  

Inside the compiler, these 'operators' are implemented as [[pattern]] :  

<!-- So the if condition could be implemented entirely clean via:  
`IF(condition:block then:block else:block?) = condition and then or !condition and else` -->  

<!-- Different syntactic forms can be lowered to the canonical form so that the emitter only needs to know the kernel backbone form  -->  

[[block]], [[code]] and [[closure]] are very similar concepts:  
* every [[data]] with the intention of being [evaluated](evaluation) is a [[block]]  
* every [[block]] with concrete binding is [[code]]  
* every [[code]] with a local-only binding is a [[closure]]  
* every [[closure]] with a name is a [[function]]  
* every [[function]] with a user type is a [[method]]  