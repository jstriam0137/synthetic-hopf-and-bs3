{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.GradedOperationMultiplication where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-assoc)
open import Cubical.Data.Nat.Order using (_<_; ≤-refl; ≤SumLeft; ≤SumRight; ≤<-trans; <≤-trans)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom; invGroupEquiv; makeIsGroupHom)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.ProjectiveCartanFunctionals as F
import HopfInvariantOne.Geometry.StableMilnorChangeOfBasis as Change
import HopfInvariantOne.Geometry.StableCompositionAcrossDegrees as Pair

module At (d e : ℕ) where
  sum = d + e
  module P = Pair.At d e using (Input)
  module C = Change.At sum using (Free; Index; Coordinates; canonical; realizes; module InWindow)
  module Window (k : ℕ) (w : sum < suc k) where
    small : d < suc k
    small = ≤<-trans ≤SumLeft w
    next : e < suc (k + d)
    next = <≤-trans (≤<-trans ≤SumRight w) ≤SumLeft
    module D = Pair.At.InDegree d e k small next w using (realizes; module T; module Row)
    module E = C.InWindow k w using (module R; coordinate-map)
    module O = F.At D.T.B.U.Space using (module C; cast)
    agree-degree : D.T.B.t ≡ suc k + (d + e)
    agree-degree = sym (+-assoc (suc k) d e)
    realized : P.Input .fst → E.R.H .fst
    realized z = subst O.C.H agree-degree (D.realizes z)
    coefficients : AbGroupHom P.Input C.Coordinates
    coefficients .fst z i = D.Row.observable i z
    coefficients .snd = makeIsGroupHom λ x y → funExt λ i → IsGroupHom.pres· (observation i .snd) x y
      where
      observation : C.Index → AbGroupHom P.Input Scalars
      observation i = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv D.T.Chart.equivalence))
        (D.T.Monomial.actual (D.Row.hs i))
    read : ∀ z → E.R.chart .fst .fst (realized z) ≡ coefficients .fst z
    read z = funExt λ i → O.cast (D.Row.M.projective i) agree-degree (D.realizes z)

  module Base = Window sum ≤-refl using (coefficients; small; next)
  multiplication : AbGroupHom P.Input C.Free
  multiplication = compGroupHom Base.coefficients (GroupEquiv→GroupHom (invGroupEquiv C.canonical))
  module Realization (k : ℕ) (w : sum < suc k) where
    module K = Window k w
    module S = Pair.At.Compare d e sum k Base.small Base.next ≤-refl K.small K.next w using (same-coefficient)
    same : ∀ z → Base.coefficients .fst z ≡ K.coefficients .fst z
    same z = funExt λ i → S.same-coefficient i z
    correct : ∀ z → K.E.R.B.equivalence .fst .fst (multiplication .fst z) ≡ K.realized z
    correct z = sym (retEq (K.E.R.chart .fst) _) ∙ cong (invEq (K.E.R.chart .fst)) path ∙ retEq (K.E.R.chart .fst) _
      where
      path = C.realizes k w (multiplication .fst z) ∙ secEq (C.canonical .fst) (Base.coefficients .fst z) ∙ same z ∙ sym (K.read z)
