{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ColoredJoinRadialTarget where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomRed; coHomFun∙; coHomHom∙; 0ₕ; 0ₕ∙)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.CofiberRadialRead as Reader
import HopfInvariantOne.Geometry.ColoredJoinRadialLayer as H
import HopfInvariantOne.Geometry.ColoredJoinModTwoRadialChart as Scalar
import HopfInvariantOne.Geometry.ColoredJoinRadialCoefficients as R
import HopfInvariantOne.Geometry.ColoredJoinParameterCells as Label
import HopfInvariantOne.Geometry.ColoredJoinTotalLayerCells as Local
import HopfInvariantOne.Geometry.ColoredJoinLayerNamedCell as Actual

realizes : (P : Type₀) (s t : ℕ) → Scalar.actual P s t .fst ≡ R.Cohomology.radial P ℤ/2 s t
realizes P s zero = refl
realizes P s (suc t) = refl

module At (B : Type₀) (b₀ : B) (m s t : ℕ) (v : Label.Label m (suc s)) where
  module U = H.At B b₀ m (suc s) t using (coordinates; on-cell; P)
  module L = Local.At B b₀ m s v using (module Cell; module Extra; module X; module Row; e)
  module D = L.Cell using (cell-map; module AtDegree; local-step)
  d = suc (s + t)
  A = cofib∙ (D.local-step .fst)
  P = U.P v
  e = L.Extra.remove
  F = Scalar.actual P (suc s) t
  private
    module Q = Reader.At {A = A} {R = cofib∙ (L.e)} {N = cofib∙ L.Row.input} {X = L.X.Layer}
      ℤ/2 d L.X.normalized e (L.Row.local v) D.cell-map
      (Actual.At.named B b₀ m s v) (coHom t ℤ/2 P) (F .fst .fst) (λ y → U.coordinates .fst .fst y v) (λ y → U.on-cell y v)
  abstract
    resolve : (y : coHomRed d ℤ/2 L.X.Layer) (x : coHom t ℤ/2 P)
      → coHomFun∙ d D.cell-map y ≡ coHomFun∙ d (≃∙map e) (R.Cohomology.radial P ℤ/2 (suc s) t .fst x)
      → U.coordinates .fst .fst y v ≡ x
    resolve y x p = Q.resolve (isoFunInjective (equivToIso (F .fst))) y x
      (p ∙ cong (λ k → coHomFun∙ d (≃∙map e) (k .fst x)) (sym (realizes P (suc s) t)))
    vanishes : (y : coHomRed d ℤ/2 L.X.Layer) → coHomFun∙ d D.cell-map y ≡ 0ₕ∙ d
      → U.coordinates .fst .fst y v ≡ 0ₕ t
    vanishes y p = Q.resolve (isoFunInjective (equivToIso (F .fst))) y (0ₕ t)
      (p ∙ sym (cong (coHomFun∙ d (≃∙map e)) (IsGroupHom.pres1 (F .snd)) ∙ IsGroupHom.pres1 (coHomHom∙ d (≃∙map e) .snd)))
