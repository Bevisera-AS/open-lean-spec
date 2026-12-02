import LeanKb.Validated
import LeanSpec.KbAdapter.Wiki

/-!
# Kernel-reducible predicates agree with their `String`-API originals

`validProcessSkillId` was rewritten over `List` so the kernel can decide it, and is
compared here, on edge cases, against the formula it replaced. The lean-kb forms it
rests on (`nonemptyText`, `ValidRequirementId`, `containsSecret`) are compared in
lean-kb's own tests, where they live.
-/

namespace LeanSpec.Tests.KernelPredicates

open LeanSpec

def samples : List String :=
  ["", " ", "\t\n", "a", " a ", "page.overview", "page..overview", ".page", "page.",
   "page.over-view_2", "1page", "page.2x", "a.b.c", "ünï", "-skill", "skill-x.y",
   "a/b", "SECRET:", "x SECRET: y", "SECRET", "secret:", "ab SECRET:cd", "SECRET:SECRET:"]

def oldNonempty (s : String) : Bool := s.any fun c => !c.isWhitespace

def oldValidProcessSkillId (s : String) : Bool :=
  oldNonempty s && !s.startsWith "." && !s.startsWith "-" &&
    s.all fun c => c.isAlphanum || c == '.' || c == '-'

def checks : Array (String × Bool) := #[
  ("validProcessSkillId agrees with the startsWith/all form",
    samples.all fun s => validProcessSkillId s == oldValidProcessSkillId s)
]

end LeanSpec.Tests.KernelPredicates
