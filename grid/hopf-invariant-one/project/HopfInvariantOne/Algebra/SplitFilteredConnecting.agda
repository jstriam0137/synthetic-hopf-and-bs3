{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.SplitFilteredConnecting where

-- Connecting cochain map for an additively split quotient of actual
-- characteristic-two complexes. The splitting need not commute with
-- the differential. Its defect gives the connecting map, and an exact
-- homotopy formula describes its composition with the quotient map.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (module AbGroupTheory)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties

module Construction {ℓ} (A B Q : ℕ → AbGroup ℓ)
  (dA : (n : ℕ) → AbGroupHom (A n) (A (suc n)))
  (dB : (n : ℕ) → AbGroupHom (B n) (B (suc n)))
  (dQ : (n : ℕ) → AbGroupHom (Q n) (Q (suc n)))
  (dB-squared : (n : ℕ) (x : B n .fst)
    → dB (suc n) .fst (dB n .fst x) ≡ AbGroupStr.0g (B (suc (suc n)) .snd))
  (dQ-squared : (n : ℕ) (x : Q n .fst)
    → dQ (suc n) .fst (dQ n .fst x) ≡ AbGroupStr.0g (Q (suc (suc n)) .snd))
  (include : (n : ℕ) → AbGroupHom (A n) (B n))
  (quotient : (n : ℕ) → AbGroupHom (B n) (Q n))
  (section : (n : ℕ) → AbGroupHom (Q n) (B n))
  (remainder : (n : ℕ) → AbGroupHom (B n) (A n))
  (include-mono : (n : ℕ) (x y : A n .fst) → include n .fst x ≡ include n .fst y → x ≡ y)
  (include-d : (n : ℕ) (x : A n .fst)
    → include (suc n) .fst (dA n .fst x) ≡ dB n .fst (include n .fst x))
  (quotient-d : (n : ℕ) (x : B n .fst)
    → quotient (suc n) .fst (dB n .fst x) ≡ dQ n .fst (quotient n .fst x))
  (quotient-section : (n : ℕ) (x : Q n .fst) → quotient n .fst (section n .fst x) ≡ x)
  (decomposition : (n : ℕ) (x : B n .fst)
    → include n .fst (remainder n .fst x)
      ≡ AbGroupStr._+_ (B n .snd) x (section n .fst (quotient n .fst x)))
  (double-zero : (n : ℕ) (x : B n .fst)
    → AbGroupStr._+_ (B n .snd) x x ≡ AbGroupStr.0g (B n .snd)) where

  module Ag (n : ℕ) = AbGroupStr (A n .snd)
  module Bg (n : ℕ) = AbGroupStr (B n .snd)
  module Qg (n : ℕ) = AbGroupStr (Q n .snd)

  connecting : (n : ℕ) → AbGroupHom (Q n) (A (suc n))
  connecting n = compGroupHom (compGroupHom (section n) (dB n)) (remainder (suc n))

  connecting-image : (n : ℕ) (x : Q n .fst)
    → include (suc n) .fst (connecting n .fst x)
      ≡ Bg._+_ (suc n) (dB n .fst (section n .fst x)) (section (suc n) .fst (dQ n .fst x))
  connecting-image n x = decomposition (suc n) (dB n .fst (section n .fst x))
    ∙ cong (Bg._+_ (suc n) (dB n .fst (section n .fst x)))
        (cong (section (suc n) .fst)
          (quotient-d n (section n .fst x) ∙ cong (dQ n .fst) (quotient-section n x)))

  private
    outgoing-image : (n : ℕ) (x : Q n .fst)
      → include (suc (suc n)) .fst (dA (suc n) .fst (connecting n .fst x))
        ≡ dB (suc n) .fst (section (suc n) .fst (dQ n .fst x))
    outgoing-image n x = include-d (suc n) (connecting n .fst x)
      ∙ cong (dB (suc n) .fst) (connecting-image n x)
      ∙ IsGroupHom.pres· (dB (suc n) .snd)
          (dB n .fst (section n .fst x)) (section (suc n) .fst (dQ n .fst x))
      ∙ cong₂ (Bg._+_ (suc (suc n))) (dB-squared n (section n .fst x)) refl
      ∙ Bg.+IdL (suc (suc n)) _

    incoming-image : (n : ℕ) (x : Q n .fst)
      → include (suc (suc n)) .fst (connecting (suc n) .fst (dQ n .fst x))
        ≡ dB (suc n) .fst (section (suc n) .fst (dQ n .fst x))
    incoming-image n x = connecting-image (suc n) (dQ n .fst x)
      ∙ cong (Bg._+_ (suc (suc n)) (dB (suc n) .fst (section (suc n) .fst (dQ n .fst x))))
          (cong (section (suc (suc n)) .fst) (dQ-squared n x)
            ∙ IsGroupHom.pres1 (section (suc (suc n)) .snd))
      ∙ Bg.+IdR (suc (suc n)) _

  connecting-chain : (n : ℕ) (x : Q n .fst)
    → dA (suc n) .fst (connecting n .fst x) ≡ connecting (suc n) .fst (dQ n .fst x)
  connecting-chain n x = include-mono (suc (suc n)) _ _
    (outgoing-image n x ∙ sym (incoming-image n x))

  private
    cancel-common : (n : ℕ) (a b c : B n .fst)
      → Bg._+_ n (Bg._+_ n a b) (Bg._+_ n a c) ≡ Bg._+_ n b c
    cancel-common n a b c = AbGroupTheory.comm-4 (B n) a b a c
      ∙ cong (λ z → Bg._+_ n z (Bg._+_ n b c)) (double-zero n a)
      ∙ Bg.+IdL n _

    defect-image : (n : ℕ) (x : B n .fst)
      → include (suc n) .fst (Ag._+_ (suc n) (remainder (suc n) .fst (dB n .fst x))
          (dA n .fst (remainder n .fst x)))
        ≡ Bg._+_ (suc n) (dB n .fst (section n .fst (quotient n .fst x)))
            (section (suc n) .fst (dQ n .fst (quotient n .fst x)))
    defect-image n x = IsGroupHom.pres· (include (suc n) .snd)
        (remainder (suc n) .fst (dB n .fst x)) (dA n .fst (remainder n .fst x))
      ∙ cong₂ (Bg._+_ (suc n)) (decomposition (suc n) (dB n .fst x))
          (include-d n (remainder n .fst x)
           ∙ cong (dB n .fst) (decomposition n x)
           ∙ IsGroupHom.pres· (dB n .snd) x (section n .fst (quotient n .fst x)))
      ∙ cancel-common (suc n) (dB n .fst x)
          (section (suc n) .fst (quotient (suc n) .fst (dB n .fst x)))
          (dB n .fst (section n .fst (quotient n .fst x)))
      ∙ Bg.+Comm (suc n) _ _
      ∙ cong (Bg._+_ (suc n) (dB n .fst (section n .fst (quotient n .fst x))))
          (cong (section (suc n) .fst) (quotient-d n x))

  connecting-after-quotient : (n : ℕ) (x : B n .fst)
    → connecting n .fst (quotient n .fst x)
      ≡ Ag._+_ (suc n) (remainder (suc n) .fst (dB n .fst x))
          (dA n .fst (remainder n .fst x))
  connecting-after-quotient n x = include-mono (suc n) _ _
    (connecting-image n (quotient n .fst x) ∙ sym (defect-image n x))
