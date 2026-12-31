{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SpanLift where

-- A system that kills kernel elements within the original frame
-- is a special case of a system with quotient refinements.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Base using (AbGroupHom; AbGroupStr)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import LoopCoefficients using (Ab)
import RefiningSpans

record Frames (V : Ab) : Type₂ where
  constructor frames
  field
    Frame : Type₁
    space : Frame → Ab
    read : (i : Frame) → AbGroupHom (space i) V
    initial : Frame

  Arrow : Frame → Frame → Type₀
  Arrow i j = Σ[ h ∈ AbGroupHom (space i) (space j) ] compGroupHom h (read j) ≡ read i

  field
    clear : (i : Frame) (x : fst (space i)) → fst (read i) x ≡ AbGroupStr.0g (snd V) →
      Σ[ h ∈ AbGroupHom (space i) (space i) ] (compGroupHom h (read i) ≡ read i) ×
        (fst h x ≡ AbGroupStr.0g (snd (space i)))
    adjoin : (i : Frame) (v : fst V) →
      Σ[ j ∈ Frame ] Arrow i j × (Σ[ x ∈ fst (space j) ] fst (read j) x ≡ v)

refine : {V : Ab} → Frames V → RefiningSpans.Frames V
refine (frames F S r i k a) = RefiningSpans.frames F S r i (λ j x p → j , k j x p) a

module For (V : Ab) (spans : Frames V) = RefiningSpans.For V (refine spans)
