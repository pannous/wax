Mathematical soundness is one of the guiding principles in the [[philosophy]] of Wax, unlike languages such as Ruby and  
Kotlin where mathematical axioms are broken.  

this is especially important and useful in [[truthiness]]  

complex [[number]]s, [[unit]]s, points, lines and planes are available in the math [[library]] via `use math`, `use complex` and units.  

<!-- ## Projective Geometric Algebra  

points, lines and planes are internally represented  
via [Projective Geometric Algebra](http://projectivegeometricalgebra.org/). Once you understand it you will never write quaternions manually again. what it brings to classical vector analysis is the differentiation between point vectors, and vectors between points, so you can express things like vector x routed at point p. Similarly you get line segments and surface segments: A typical surface in computer graphics is now one cohesive mathematical object as addition of three tensors: One location vector and two 'span' tensors. note how these span vectors create a limited surface and not a whole plane as in classical vector analysis. -->  

## Hyperreals  

[[Hyperreals]]  

1/89 = ∑ fib(i) / 10^i  

# Operators  

∆=∇•∇ ∇·∇ Laplacian ∑∂ₓ²  
∇ Nabla Gradient ∇× curl ∇· divergence  

# Maxwell  

∇•E=ρ/ε₀ Gauss "point charge density"  
∇•B=0 no monopol  
∇×E=∂ₜB Faraday Induction  
∇×B=∂ₜE + I·μ₀ Ampère Induction  

∂ₜE needs to be scaled by ε₀μ₀ and even in quantum theory is usually not unified with current I  