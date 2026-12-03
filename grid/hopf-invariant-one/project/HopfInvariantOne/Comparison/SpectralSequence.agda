{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Comparison.SpectralSequence where

-- A cohomological spectral sequence beginning at page two.  Index t
-- denotes page r=t+2.  Bidegrees are genuine integers, so terms outside
-- the first quadrant are explicit contractible groups rather than
-- clamped natural-number indices.  The next page is specified by an
-- equivalence from the actual kernel/image quotient in Homology.agda.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Int as Int
open import Cubical.Data.Int.Order as Order
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import HopfInvariantOne.Comparison.Homology as H
import HopfInvariantOne.Comparison.AbstractHomology as AH
open import HopfInvariantOne.Comparison.GroupTools

Bidegree : Type
Bidegree = ℤ × ℤ

column : Bidegree → ℤ
column = fst

row : Bidegree → ℤ
row = snd

width height : ℕ → ℤ
width t = pos (suc (suc t))
height t = pos (suc t)

forward backward : ℕ → Bidegree → Bidegree
forward t (p , q) = (p + width t) , (q - height t)
backward t (p , q) = (p - width t) , (q + height t)

forward-backward : (t : ℕ) (c : Bidegree) → forward t (backward t c) ≡ c
forward-backward t (p , q) = ΣPathP (minusPlus (width t) p , plusMinus (height t) q)

backward-forward : (t : ℕ) (c : Bidegree) → backward t (forward t c) ≡ c
backward-forward t (p , q) = ΣPathP (plusMinus (width t) p , minusPlus (height t) q)

record Sequence (ℓ : Level) : Type (ℓ-suc ℓ) where
  field
    Entry : ℕ → Bidegree → AbGroup ℓ
    differential : (t : ℕ) (c : Bidegree)
      → AbGroupHom (Entry t c) (Entry t (forward t c))

  incoming : (t : ℕ) (c : Bidegree)
    → AbGroupHom (Entry t (backward t c)) (Entry t c)
  incoming t c = compGroupHom (differential t (backward t c))
    (castHom (Entry t) (forward-backward t c))

  field
    differential-squared-zero : (t : ℕ) (c : Bidegree)
      (x : Entry t (backward t c) .fst)
      → differential t c .fst (incoming t c .fst x)
        ≡ AbGroupStr.0g (Entry t (forward t c) .snd)

  complex : ℕ → Bidegree → H.ShortComplex ℓ
  complex t c = record
    { Incoming = Entry t (backward t c)
    ; Middle = Entry t c
    ; Outgoing = Entry t (forward t c)
    ; incoming = incoming t c
    ; outgoing = differential t c
    ; square-zero = differential-squared-zero t c
    }

  field
    next-page : (t : ℕ) (c : Bidegree)
      → AbGroupEquiv (AH.Homology (complex t c)) (Entry (suc t) c)
    negative-column : (t : ℕ) (c : Bidegree) → column c < pos 0
      → isContr (Entry t c .fst)
    negative-row : (t : ℕ) (c : Bidegree) → row c < pos 0
      → isContr (Entry t c .fst)

record Morphism {ℓ : Level} (source target : Sequence ℓ) : Type ℓ where
  private
    module S = Sequence source
    module T = Sequence target
  field
    onPage : (t : ℕ) (c : Bidegree) → AbGroupHom (S.Entry t c) (T.Entry t c)
    differential-natural : (t : ℕ) (c : Bidegree) (x : S.Entry t c .fst)
      → onPage t (forward t c) .fst (S.differential t c .fst x)
        ≡ T.differential t c .fst (onPage t c .fst x)

  chain-map : (t : ℕ) (c : Bidegree) → H.ChainMap (S.complex t c) (T.complex t c)
  chain-map t c = record
    { onIncoming = onPage t (backward t c)
    ; onMiddle = onPage t c
    ; onOutgoing = onPage t (forward t c)
    ; incoming-square = λ x →
        cast-natural (S.Entry t) (T.Entry t) (onPage t) (forward-backward t c)
          (S.differential t (backward t c) .fst x)
        ∙ cong (castHom (T.Entry t) (forward-backward t c) .fst)
            (differential-natural t (backward t c) x)
    ; outgoing-square = differential-natural t c
    }

  field
    next-natural : (t : ℕ) (c : Bidegree)
      (x : AH.Homology (S.complex t c) .fst)
      → onPage (suc t) c .fst (S.next-page t c .fst .fst x)
        ≡ T.next-page t c .fst .fst (AH.onHomologyHom {S = S.complex t c} {T = T.complex t c} (chain-map t c) .fst x)

module Comparison {ℓ : Level} {source target : Sequence ℓ}
  (morphism : Morphism source target) where
  private
    module S = Sequence source
    module T = Sequence target
  open Morphism morphism public

  module Next (t : ℕ) (c : Bidegree) = EquivalentMaps
    {A = AH.Homology (S.complex t c)}
    {B = AH.Homology (T.complex t c)}
    {A' = S.Entry (suc t) c} {B' = T.Entry (suc t) c}
    (AH.onHomologyHom {S = S.complex t c} {T = T.complex t c} (chain-map t c)) (onPage (suc t) c)
    (S.next-page t c) (T.next-page t c) (next-natural t c)

  negative-column-bijective : (t : ℕ) (c : Bidegree)
    → column c < pos 0 → Bijective (onPage t c)
  negative-column-bijective t c p = contr-bijective (onPage t c)
    (S.negative-column t c p) (T.negative-column t c p)

  negative-row-bijective : (t : ℕ) (c : Bidegree)
    → row c < pos 0 → Bijective (onPage t c)
  negative-row-bijective t c p = contr-bijective (onPage t c)
    (S.negative-row t c p) (T.negative-row t c p)
