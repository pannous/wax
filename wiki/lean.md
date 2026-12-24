Suggested renames/aliases for unreadable Lean names  

by => proof !  
goal Nice how is it called in our language?  

Core proof language  
Current Lean	Proposed replacement(s)	Meaning  
rfl	✓,refl,reflexivity,trivial,by definition	Equality by definitional reduction  
rw	rewrite	Substitute using an equality  
rwa	rewrite_close	Rewrite and close the goal  
simp	simplify	Simplify using lemmas  
simpa	simplify_close	Simplify and close  
dsimp	reduce	Definitional simplification  
intro	assume	Introduce a hypothesis  
intros	assume	Introduce hypotheses ( List overload )  
rcases	destructure	Recursive case decomposition  
rintro	assume	Introduce and destructure (pattern overload)  
subst	substitute	Eliminate using "by equality"  
congr	congruence	Apply congruence  
symm	symmetry,reverse	Apply symmetry  
trans	transitivity	Apply transitivity  
exfalso	contradiction	Reduce the goal to falsity  
obtain	extract	Obtain witnesses or hypotheses  
refine	construct	Provide a partial proof term  
exact	conclude	Provide the complete proof  
sorry	unproven (also sorry, pending)	Explicit proof placeholder  
admit	unproven	Same placeholder mechanism  

Automated proof tactics  
Current Lean / Mathlib	Proposed replacement  
omega	integer_arithmetic  
linarith	linear_arithmetic  
nlinarith	nonlinear_arithmetic  
polyrith	polynomial_arithmetic  
norm_num	evaluate  
ring	polynomial_identity  
ring_nf	normalize_polynomial  
field_simp	clear_denominators  
abel	abelian_identity  
aesop	auto  
tauto	tautology  
grind	solve  
ac_rfl	rearrange  
norm_cast	normalize_coercions  
push_neg	distribute_negation  
ext	extensionality  
funext	pointwise  
by_contra	by_contradiction  
exact?	find_proof  
apply?	find_lemma  
conv	focus  
whnf	reduce_head  

These correspond to existing tactics in Lean and Mathlib.  
GitHub+2  

Language keywords  
Current Lean	Proposed replacement  
def	define  
fun	λ  
abbrev	alias  
inductive	datatype  
structure	record  
instance	implement  
deriving	derive  
open	using  
mutual	recursive  
noncomputable	noncomputable  
opaque	opaque  
variable	given  
by	proof  
have	claim  
calc	derive  
suffices	sufficient  
termination_by	decreases  
decreasing_by	termination_proof  

Fundamental types and functions  
Current Lean	Proposed replacement  
Nat	ℕ  
Int	ℤ  
Rat	ℚ  
Prop	Proposition  
Sort	Universe  
PUnit	Unit  
Prod	Pair  
Sum	Either  
Subtype	Subset  
Sigma	DependentPair  
ULift	UniverseLift  
Eq.refl	Eq.reflexivity  
Eq.rec	Eq.transport  
Eq.mp	Eq.forward  
Eq.mpr	Eq.backward  
congrArg	congruence  
congrFun	pointwiseEquality  
propext	propositionalExtensionality  
False.elim	absurd  
Or.inl	Or.left  
Or.inr	Or.right  
Exists.intro	Exists.witness  
Coe	Coercion  
BEq	BooleanEquality  
OfNat	FromNatural  
HAdd	HeterogeneousAddition  
id	identity  
Function.comp	compose  

def puts (x : String) : IO Unit := do  
  IO.println x  

def puts (x : String) : IO Unit :=  
  IO.println x  

There is no fundamental type-theoretic reason to require an explicit do keyword; it primarily establishes a syntactic and elaboration context.  