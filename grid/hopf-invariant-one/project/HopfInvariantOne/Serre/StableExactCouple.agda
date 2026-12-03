{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Serre.StableExactCouple where

-- A positive-range presentation of a stable cohomological exact couple.
-- All homotopy groups have a fixed offset t. Raising coefficient and
-- Whitehead degrees supplies the connecting map without negative pi.
-- Page r has differential of bidegree (r+2,-r-1).

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
import HopfInvariantOne.Comparison.Homology as H
import HopfInvariantOne.Comparison.AbstractHomology as AH

advance : ℕ → ℕ → ℕ
advance r q = suc (suc (r + q))

record Couple (r : ℕ) (ℓ : Level) : Type (ℓ-suc ℓ) where
  field
    Absolute Layer : ℕ → ℕ → ℕ → AbGroup ℓ
    step : (N q t : ℕ) → AbGroupHom (Absolute N (suc q) t) (Absolute N q t)
    connecting : (N q t : ℕ) → AbGroupHom (Absolute N q t) (Layer N q t)
    inclusion : (N q t : ℕ) → AbGroupHom (Layer N q t) (Absolute (suc N) (advance r q) t)
    connecting-after-step : (N q t : ℕ) (x : Absolute N (suc q) t .fst)
      → connecting N q t .fst (step N q t .fst x)
        ≡ AbGroupStr.0g (Layer N q t .snd)
    inclusion-after-connecting : (N q t : ℕ) (x : Absolute N q t .fst)
      → inclusion N q t .fst (connecting N q t .fst x)
        ≡ AbGroupStr.0g (Absolute (suc N) (advance r q) t .snd)
    step-after-inclusion : (N q t : ℕ) (x : Layer N q t .fst)
      → step (suc N) (suc (r + q)) t .fst (inclusion N q t .fst x)
        ≡ AbGroupStr.0g (Absolute (suc N) (suc (r + q)) t .snd)
    exact-connecting : (N q t : ℕ) (x : Absolute N q t .fst)
      → isInKer (connecting N q t) x → isInIm (step N q t) x
    exact-inclusion : (N q t : ℕ) (x : Layer N q t .fst)
      → isInKer (inclusion N q t) x → isInIm (connecting N q t) x
    exact-step : (N q t : ℕ) (x : Absolute (suc N) (advance r q) t .fst)
      → isInKer (step (suc N) (suc (r + q)) t) x
      → isInIm (inclusion N q t) x

module Construction {r : ℕ} {ℓ : Level} (C : Couple r ℓ) where
  open Couple C

  differential : (N q t : ℕ)
    → AbGroupHom (Layer N q t) (Layer (suc N) (advance r q) t)
  differential N q t = compGroupHom (inclusion N q t)
    (connecting (suc N) (advance r q) t)

  differential-squared-zero : (N q t : ℕ) (x : Layer N q t .fst)
    → differential (suc N) (advance r q) t .fst (differential N q t .fst x)
      ≡ AbGroupStr.0g (Layer (suc (suc N)) (advance r (advance r q)) t .snd)
  differential-squared-zero N q t x =
    cong (connecting (suc (suc N)) (advance r (advance r q)) t .fst)
      (inclusion-after-connecting (suc N) (advance r q) t (inclusion N q t .fst x))
    ∙ IsGroupHom.pres1 (connecting (suc (suc N)) (advance r (advance r q)) t .snd)

  complex : (N q t : ℕ) → H.ShortComplex ℓ
  complex N q t = record
    { Incoming = Layer N q t
    ; Middle = Layer (suc N) (advance r q) t
    ; Outgoing = Layer (suc (suc N)) (advance r (advance r q)) t
    ; incoming = differential N q t
    ; outgoing = differential (suc N) (advance r q) t
    ; square-zero = differential-squared-zero N q t
    }

  NextLayer : (N q t : ℕ) → AbGroup ℓ
  NextLayer N q t = AH.Homology (complex N q t)
