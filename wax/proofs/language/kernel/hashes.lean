/- The hashes of texts and levels, and the makers of the terms that hold levels. -/
import rounds
namespace Language.Kernel
open Language.Forms
set_option maxRecDepth 100000

theorem bytes_long (bytes : ByteArray) : bytes.toList.length = bytes.size := by
  have loop : ∀ rest place taken, rest + place = bytes.size → (ByteArray.toList.loop bytes place taken).length = taken.length + rest := by
    intro rest
    induction rest with
    | zero => intro place taken whole; rw [ByteArray.toList.loop, ite_eq_right (by omega)]; simp
    | succ rest ih => intro place taken whole; rw [ByteArray.toList.loop, ite_eq_left (by omega), ih (place + 1) _ (by omega)]; simp; omega
  simpa [ByteArray.toList] using loop bytes.size 0 [] (by omega)
def hashOfBytes (bytes : List UInt8) : Int := bytes.foldl (fun hash byte => bitsAnd (hash * 31 + byte.toNat) 16777215) 0
theorem hashed_more {all : List UInt8} {done : Nat} (within : done < all.length) : hashOfBytes (all.take (done + 1)) = bitsAnd (hashOfBytes (all.take done) * 31 + all[done].toNat) 16777215 := by
  rw [hashOfBytes, List.take_succ_eq_append_getElem within, List.foldl_append]; rfl
def textHash (t : String) : Int := hashOfBytes t.toUTF8.toList
set_option maxHeartbeats 2000000
macro "hashing% " name:str : term => `(variable% $name ∈ "hashed (text, int) -> int")
theorem text_hashed (t : String) : Gives exported (key% "hashed (text, int) -> int") [.text t, .int 16777216] (.int (textHash t)) := by
  intro state
  have size : (t.toByteArray.size : Int) = t.toByteArray.toList.length := by rw [bytes_long]
  have byte (place : Nat) (byte : UInt8) (is : t.toByteArray.toList[place]? = some byte) : Gives exported (key% "byte_at (text, int) -> int") [.text t, .int place] (.int byte.toNat) := by
    have : ¬ (place : Int) < 0 := by omega
    word_does [is, this]
  have bytes : Gives exported (key% "byte_count (text) -> int") [.text t] (.int t.toByteArray.toList.length) := by word_does []; exact size
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  body_does [↓(above _ _).calls, ↓(subtracted _ _).calls, ↓(added _ _).calls, ↓(anded _ _).calls, ↓(same_ints _ _).calls, ↓bytes.calls, show bitsAnd 16777216 16777215 = 0 by decide]
  unfold textHash
  simp only [String.toUTF8_eq_toByteArray]
  generalize t.toByteArray.toList = all at *
  refine Meets.each (fun done now => now.read (hashing% "t") = some (.text t) ∧ now.read (hashing% "low") = some (.int 16777215) ∧ now.read (hashing% "first·") = some (.int 0) ∧
    now.read (hashing% "hash") = some (.int (hashOfBytes (all.take done))) ∧ now.globals = state.globals ∧ now.world = state.world ∧ now.objects = state.objects) all.length rfl ?_ ?_ ?_
  · rintro done now within ⟨t_is, low_is, first_is, hash_is, globals, world, objects⟩
    have here := byte done _ (List.getElem?_eq_getElem within)
    generalize ends : Post.onValue _ _ = post
    clear bytes size byte
    round_does [t_is, low_is, first_is, hash_is, ↓on_round, ↓(above _ _).calls, ↓(subtracted _ _).calls, ↓(added _ _).calls, ↓(multiplied _ _).calls, ↓(anded _ _).calls, ↓here.calls]
    exact ⟨⟨(hashed_more within).symm, globals, world, objects⟩, by simp [limitOf]⟩
  · exact ⟨by reads, by reads, by reads, by reads [hashOfBytes], rfl, rfl, rfl⟩
  · rintro now ⟨_, _, _, hash_is, globals, world, objects⟩
    round_does [hash_is, globals, world, objects, locals_read]

def Level.hash : Level → Int
  | .zero => 1
  | .successor of => mixed 2 of.hash
  | .max left right => mixed (mixed 3 left.hash) right.hash
  | .imax left right => mixed (mixed 4 left.hash) right.hash
  | .parameter name => mixed 5 (textHash name)
theorem level_hash_there : exported.function (key% "level_hash (Level) -> int") = some (function% "level_hash (Level) -> int") := by known
theorem level_hashed (level : Level) : Gives exported (key% "level_hash (Level) -> int") [level.held] (.int level.hash) := by
  have zero : Gives exported (key% "LEVEL_ZERO_HASH () -> int") [] (.int 1) := by word_does []
  have successor : Gives exported (key% "LEVEL_SUCCESSOR_HASH () -> int") [] (.int 2) := by word_does []
  have max : Gives exported (key% "LEVEL_MAX_HASH () -> int") [] (.int 3) := by word_does []
  have imax : Gives exported (key% "LEVEL_IMAX_HASH () -> int") [] (.int 4) := by word_does []
  have parameter : Gives exported (key% "LEVEL_PARAMETER_HASH () -> int") [] (.int 5) := by word_does []
  have hashes : Gives exported (key% "NAME_HASHES () -> int") [] (.int 16777216) := by word_does []
  induction level with
  | zero => intro state; refine .of_does level_hash_there rfl ?_; body_does [Level.held, Level.hash, ↓zero.calls]
  | successor of ih => intro state; refine .of_does level_hash_there rfl ?_; body_does [Level.held, Level.hash, ↓successor.calls, ↓ih.calls, ↓(mixes _ _).calls]
  | max left right ih jh => intro state; refine .of_does level_hash_there rfl ?_; body_does [Level.held, Level.hash, ↓max.calls, ↓ih.calls, ↓jh.calls, ↓(mixes _ _).calls]
  | imax left right ih jh => intro state; refine .of_does level_hash_there rfl ?_; body_does [Level.held, Level.hash, ↓imax.calls, ↓ih.calls, ↓jh.calls, ↓(mixes _ _).calls]
  | parameter name => intro state; refine .of_does level_hash_there rfl ?_; body_does [Level.held, Level.hash, ↓parameter.calls, ↓hashes.calls, ↓(text_hashed _).calls, ↓(mixes _ _).calls]
theorem level_open_there : exported.function (key% "level_open (Level) -> bool") = some (function% "level_open (Level) -> bool") := by known
theorem level_open_is (level : Level) : Gives exported (key% "level_open (Level) -> bool") [level.held] (.truth level.isOpen) := by
  induction level with
  | max left right ih jh | imax left right ih jh =>
    intro state; refine .of_does level_open_there rfl ?_; body_does [Level.held, Level.isOpen, ↓ih.calls, ↓jh.calls]
    cases left.isOpen <;> simp
  | successor of ih => intro state; refine .of_does level_open_there rfl ?_; body_does [Level.held, Level.isOpen, ↓ih.calls]
  | _ => intro state; refine .of_does level_open_there rfl ?_; body_does [Level.held, Level.isOpen]
theorem universe_made (level : Level) (state : State) : Makes (key% "universe (Level) -> Term") [level.held] state (.sort level) := by
  have tag : Gives exported (key% "SORT_HASH () -> int") [] (.int 13) := by word_does []
  refine Calls.of_does (function := _) (by known) (by rfl) ?_
  body_does [↓tag.calls, ↓(level_hashed _).calls, ↓(level_open_is _).calls, ↓(mixes _ _).calls]
  makes made (.sort level) rfl rfl rfl rfl
end Language.Kernel
