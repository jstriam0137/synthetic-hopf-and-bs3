{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MayBigradedBasis where

-- An actual basis, with its literal representative in the image quotient,
-- for the normalized, internally homogeneous, positive May weight slice.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Data.Nat using (ℕ; suc; isSetℕ)
open import Cubical.Data.Nat.Order using (≤-reflexive)
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; isSetBool; _and_)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
import HopfInvariantOne.Algebra.MilnorNormalized as MN
import HopfInvariantOne.Algebra.MilnorInternalGrading as Internal
import HopfInvariantOne.Algebra.MayNormalizedBasis as NB
import HopfInvariantOne.Algebra.MayBigradedSlices as Slices
import HopfInvariantOne.Algebra.PolynomialSelectorIntersection as Intersect
import HopfInvariantOne.Algebra.PolynomialSubsetBasis as PB
import HopfInvariantOne.Algebra.DirectSumSelection as DS
import HopfInvariantOne.Algebra.DirectSumEquivalences as Reindex
open import HopfInvariantOne.Algebra.BooleanReflection using (and-left; and-right)

module Positive (d p q : ℕ) where
  module X = Slices.Positive d p q
  module A = X.A
  module F = X.F
  module N = NB.Positive p q
  module P = N.P
  module W = X.Q.F.W
  module G = Internal.At q
  module C = Intersect.Construction W.Variable N.selected (G.G.in-degree d)
  module B = PB.Construction W.Variable C.both

  Index = Σ[ m ∈ P.Monomial ] MN.Normalized q (P.monomial-value m)
    × (G.G.degree m ≡ d) × (W.weight m ≡ suc p)

  index-proof : ∀ m → isProp (MN.Normalized q (P.monomial-value m)
    × (G.G.degree m ≡ d) × (W.weight m ≡ suc p))
  index-proof m = isProp× (MN.Normalized.isPropNormalized q _) (isProp× (isSetℕ _ _) (isSetℕ _ _))

  selector-iso : Iso Index B.D.Index
  Iso.fun selector-iso (m , norm , deg , wt) = m ,
    cong₂ _and_ (N.selected-complete m norm wt) (G.G.in-degree-complete d m deg)
  Iso.inv selector-iso (m , chosen) =
    let first = and-left (N.selected m) (G.G.in-degree d m) chosen
        second = and-right (N.selected m) (G.G.in-degree d m) chosen
    in m , N.selected-normal m first , G.G.in-degree-sound d m second , N.selected-weight m first
  Iso.sec selector-iso _ = Σ≡Prop (λ _ → isSetBool _ _) refl
  Iso.ret selector-iso _ = Σ≡Prop index-proof refl

  module Words = DS.Construction Index (λ _ → CommRing→AbGroup BoolCR)
  private module Reorder = Reindex.Reindex Index B.D.Index (isoToEquiv selector-iso) (CommRing→AbGroup BoolCR)

  toSlice : AbGroupHom C.Both.Group X.Slice
  toSlice .fst x = N.basisToSlice .fst (C.to-left .fst x) , C.to-right .fst x .snd
  toSlice .snd = makeIsGroupHom λ x y → X.slice-ext refl

  fromSlice : AbGroupHom X.Slice C.Both.Group
  fromSlice .fst x = C.intersect (N.sliceToBasis .fst (x .fst)) (x .snd)
  fromSlice .snd = makeIsGroupHom λ x y → kerGroup≡ C.Both.discard refl

  slice-equivalence : AbGroupEquiv C.Both.Group X.Slice
  slice-equivalence .fst = isoToEquiv (iso (toSlice .fst) (fromSlice .fst)
    (λ x → X.slice-ext refl) (λ x → kerGroup≡ C.Both.discard refl))
  slice-equivalence .snd = toSlice .snd

  class-map : AbGroupEquiv X.Slice (A.Gr (suc p) q)
  class-map .fst = isoToEquiv (iso (X.Result.quotientSection .fst) X.Result.quotientProject
    X.Result.section-project X.Result.project-section)
  class-map .snd = X.Result.quotientSection .snd

  equivalence : AbGroupEquiv Words.Total (A.Gr (suc p) q)
  equivalence = compGroupEquiv (compGroupEquiv Reorder.equivalence B.equivalence)
    (compGroupEquiv slice-equivalence class-map)

  representative : (i : Index) → F.Filtered (suc p) q .fst
  representative (m , norm , deg , wt) =
    ((P.monomial-value m , funExt norm) , G.G.monomial d m deg .snd) ,
    X.Q.F.monomial (suc p) m (≤-reflexive wt) .snd

  monomial-class : Index → A.Gr (suc p) q .fst
  monomial-class i = A.Quotient.class (suc p) q (representative i)

  on-basis : ∀ i → equivalence .fst .fst (Words.basis i .fst true) ≡ monomial-class i
  on-basis i = cong (A.Quotient.class (suc p) q) (X.stage-ext (B.on-basis (Iso.fun selector-iso i)))
