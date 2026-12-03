{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.SteenrodSource.CoefficientHorner where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Transport
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Instances.IntMod
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Rings.RPinf
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.sum-temp2

open PlusBis

-- A small abstract computation rule prevents repeated elaboration of the
-- projective Thom equivalence in later concrete coefficient computations.
abstract
  decode : (n : ℕ) → EM ℤ/2 ˣ n → EM ℤ/2 1 → EM ℤ/2 n
  decode n = Iso.inv (RP→EM-ℤ/2-CharacIso n)

  decode-source : (n : ℕ) (v : EM ℤ/2 ˣ n) (t : EM ℤ/2 1)
    → decode n v t ≡ Iso.inv (RP→EM-ℤ/2-CharacIso n) v t
  decode-source n v t = refl

  decode-zero : (a : EM ℤ/2 0) (t : EM ℤ/2 1) → decode 0 a t ≡ a
  decode-zero a t = refl

  decode-step : (n : ℕ) (v : EM ℤ/2 ˣ (suc n)) (t : EM ℤ/2 1)
    → decode (suc n) v t
      ≡ ⌣ₖ₂' 1 n t (decode n (v .fst) t) +ₖ v .snd
  decode-step n v t = cong (_+ₖ v .snd)
    (cong (λ p → subst (EM ℤ/2) p (⌣ₖ₂ {n = 1} {m = n} t (decode n (v .fst) t)))
      (isSetℕ _ _ (+'-suc₁ n) (+'≡+ 1 n)))

  decode-reconstruction : (n : ℕ) (f : EM ℤ/2 1 → EM ℤ/2 n) (t : EM ℤ/2 1)
    → decode n (Iso.fun (RP→EM-ℤ/2-CharacIso n) f) t ≡ f t
  decode-reconstruction n f t = funExt⁻ (Iso.ret (RP→EM-ℤ/2-CharacIso n) f) t

abstract
  encode-from-evaluation : (n : ℕ) (f : EM ℤ/2 1 → EM ℤ/2 n) (v : EM ℤ/2 ˣ n)
    → ((t : EM ℤ/2 1) → decode n v t ≡ f t)
    → Iso.fun (RP→EM-ℤ/2-CharacIso n) f ≡ v
  encode-from-evaluation n f v equality =
    cong (Iso.fun (RP→EM-ℤ/2-CharacIso n))
      (sym (funExt λ t → sym (decode-source n v t) ∙ equality t))
    ∙ Iso.sec (RP→EM-ℤ/2-CharacIso n) v

open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Homotopy.EilenbergMacLane.Properties

abstract
  universal-cup-cancel : (n : ℕ) (f g : EM ℤ/2 1 → EM ℤ/2 n)
    → ((t : EM ℤ/2 1) → ⌣ₖ₂ {n = 1} {m = n} t (f t) ≡ ⌣ₖ₂ {n = 1} {m = n} t (g t))
    → f ≡ g
  universal-cup-cancel n f g equality =
    sym (retEq (⌣RP∞'Equiv n) f)
    ∙ cong (invEq (⌣RP∞'Equiv n))
        (→∙Homogeneous≡ (isHomogeneousEM (1 +' n)) (funExt equality))
    ∙ retEq (⌣RP∞'Equiv n) g
