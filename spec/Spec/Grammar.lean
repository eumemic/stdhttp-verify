import Spec.Framing

/-!
# The request line and the header lines, as the grammar has them

The words of the request grammar (`Spec.Message`) that used to sit beside the parsers' soundness proofs
(`Spec.RequestLineSound`, `Spec.HeaderSound`), and the one byte class they took from the patched
`Std.Http`. Nothing here imports `HttpFix`, so the grammar (`Spec.Chunked`, `Spec.Framing`,
`Spec.Grammar`, `Spec.Message`, `Spec.Unique`) builds on its own, as the library `Grammar`, and can
be imported beside Lean's own `Std.Http`.
-/

namespace HttpSpec.Chunked

/-- `field-vchar / SP / HTAB`, ASCII-only as in `Std.Http`: the same function as its
`isFieldContent`, on which the header-line parser runs. -/
def isFieldContent (b : UInt8) : Bool := (0x21 ≤ b && b ≤ 0x7E) || b == 0x20 || b == 0x09

end HttpSpec.Chunked

namespace HttpSpec.Strict

/-- `*CRLF`: the empty lines a server ignores before a request line (RFC 9112 §2.2). -/
inductive EmptyLines : List UInt8 → Prop
  | nil : EmptyLines []
  | cons {l} : EmptyLines l → EmptyLines (Chunked.CRLF ++ l)

/-- The bytes of a request line preceded by empty lines: method `m`, target `t`, version digits
`major` and `minor`. -/
def RequestLineBytes (w m t : List UInt8) (major minor : UInt8) : Prop :=
  ∃ e, EmptyLines e ∧ Chunked.Token m ∧ t ≠ [] ∧ (∀ b ∈ t, Chunked.isVChar b = true) ∧
    Chunked.isDigit major = true ∧ Chunked.isDigit minor = true ∧
    w = e ++ m ++ [Chunked.SP] ++ t ++ [Chunked.SP] ++ Chunked.ascii "HTTP/" ++ [major] ++
      Chunked.ascii "." ++ [minor] ++ Chunked.CRLF

/-- What one call of the header-line parser consumed: the `CRLF` ending the header section
(`none`), or `name ":" w₁ value w₂ CRLF` (`some (name, value)`). -/
def HeaderLineConsumed (w : List UInt8) : Option (List UInt8 × List UInt8) → Prop
  | none => w = Chunked.CRLF
  | some (name, value) => ∃ w₁ w₂, w = name ++ [Chunked.COLON] ++ w₁ ++ value ++ w₂ ++ Chunked.CRLF ∧
      Chunked.Token name ∧ Chunked.OWS w₁ ∧ (∀ b ∈ value, Chunked.isFieldContent b = true) ∧
      Chunked.OWS w₂

end HttpSpec.Strict
