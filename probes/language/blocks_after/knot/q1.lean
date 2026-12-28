import counts_run
namespace Language.Kernel
open Language.Forms Language.Forms.Typing
#print int_lines_variables
set_option pp.deepTerms false in
#check @int_lines_typed1
#check @int_lines_typed2
#check @int_lines_once
#check @count_declared_goes
