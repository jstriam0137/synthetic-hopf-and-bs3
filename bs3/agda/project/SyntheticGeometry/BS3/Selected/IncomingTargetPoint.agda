{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.IncomingTargetPoint where

open import Cubical.Foundations.Prelude
import SyntheticGeometry.BS3.Selected.IncomingTargetInduction as Induction
import SyntheticGeometry.BS3.Selected.IncomingPointLeft as Left
import SyntheticGeometry.BS3.Selected.IncomingPointRight as Right
import SyntheticGeometry.BS3.Selected.IncomingTargetReaderForm as ReaderForm

module Point {ℓ₀ ℓ₁ ℓ₂ : Level} {X : Type ℓ₀} {Y : Type ℓ₁} {Z : Type ℓ₂}
  (f : X → Y) (g : Y → Z) (x : X) where

  module P = Induction.Induction f g x
  module L = Left.Radial f g x
  module R = Right.Radial f g x

  opaque
    unfolding ReaderForm.Form.word
    comparison : P.Statement P.point
    comparison i j k = hcomp (λ r → λ where
      (i = i0) → L.radial r j k
      (i = i1) → R.radial r j k
      (j = i0) → L.radial r i0 k
      (j = i1) → L.radial r i1 k
      (k = i0) → L.radial r j i0
      (k = i1) → L.radial r j i1) (g (f x))
