{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.BorelFiniteTensor where

-- Factor i has fiber degree a_i+1 and transgresses on conventional
-- page a_i+2. An arbitrary finite list of such factors has the actual
-- differential sum and actual homology of the immediately following
-- stage. This module constructs the total groups, before bidegree slices.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
import Cubical.Data.Empty
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.TensorProduct
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import HopfInvariantOne.Algebra.TensorContraction as TC
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Algebra.BoolTensorUnit as Unit
import HopfInvariantOne.Comparison.TensorEquivalences as TE
import HopfInvariantOne.Serre.BorelFactor as F
import HopfInvariantOne.Serre.BorelSplitComplex as Split

S = AC.Scalars
private
  scalar-twice = CF.CharacteristicTwo.double-zero BoolCR refl
  scalar-idle = Split.Idle.result S scalar-twice
  factor-idle = Split.Idle.result F.M.Group F.M.double-zero
  active : Split.Retraction F.M.Group S
  active = record { complex = F.contracted ; read = F.M.augmentation ; include = F.M.unit
                  ; retract = AC.Augmented.augmentation-unit F.augmented
                  ; projected = AC.Augmented.projection-is-augmentation F.augmented }

Factor : ℕ → ℕ → AbGroup ℓ-zero
Factor zero a = F.M.Group
Factor (suc t) zero = S
Factor (suc t) (suc a) = Factor t a

factor-step : ∀ t a → Split.Retraction (Factor t a) (Factor (suc t) a)
factor-step zero zero = active
factor-step zero (suc a) = factor-idle
factor-step (suc t) zero = scalar-idle
factor-step (suc t) (suc a) = factor-step t a

Stage : ℕ → List ℕ → AbGroup ℓ-zero
Stage t [] = S
Stage t (a ∷ as) = Factor t a ⨂ Stage t as

passage : ∀ t as → Split.Retraction (Stage t as) (Stage (suc t) as)
passage t [] = scalar-idle
passage t (a ∷ as) = Split.Tensor.result (factor-step t a) (passage t as)

module Page (t : ℕ) (as : List ℕ) where
  module P = Split.Retraction (passage t as)
  module C = TC.Contracted P.complex
  module H = Split.Homology (passage t as) using (stage; module Z; equivalence; on-class)
  next : AbGroupEquiv H.Z.Homology (Stage (suc t) as)
  next = H.equivalence
  next-on-class : ∀ z → next .fst .fst (H.Z.class z) ≡ P.read .fst (z .fst)
  next-on-class = H.on-class

differential-sum : ∀ t a as (x : Factor t a .fst) (y : Stage t as .fst)
  → Page.C.differential t (a ∷ as) .fst (x ⊗ y)
  ≡ AbGroupStr._+_ (Stage t (a ∷ as) .snd)
    ((TC.Contracted.differential (Split.Retraction.complex (factor-step t a)) .fst x) ⊗ y)
    (x ⊗ Page.C.differential t as .fst y)
differential-sum t a as x y = refl

-- The fundamental bound for the finite algebraic model: at precision t
-- strictly beyond all factor indices only the tensor unit survives.
AllBelow : ℕ → List ℕ → Type₀
AllBelow t [] = 0 ≡ 0
AllBelow t (a ∷ as) = Σ[ p ∈ a < t ] AllBelow t as

expired : ∀ t a → a < t → AbGroupEquiv (Factor t a) S
expired zero a p = Cubical.Data.Empty.rec (¬-<-zero p)
expired (suc t) zero p = idGroupEquiv
expired (suc t) (suc a) p = expired t a (pred-≤-pred p)

terminal : ∀ t as → AllBelow t as → AbGroupEquiv (Stage t as) S
terminal t [] _ = idGroupEquiv
terminal t (a ∷ as) (pa , rest) = compGroupEquiv
  (TE.Equivalence.equivalence (expired t a pa) (terminal t as rest))
  (Unit.Construction.equivalence S scalar-twice)
