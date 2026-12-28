import derived_trial
namespace Language.Kernel
open Language.Forms Language.Forms.Typing Language.Derived
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option maxErrors 1000
signed_functions
axiom trial_ground : Ground (lexicon Signed kept_types) Setting
typed_functions trial_ground doors trial_door
#print axioms signed_typed
end Language.Kernel
