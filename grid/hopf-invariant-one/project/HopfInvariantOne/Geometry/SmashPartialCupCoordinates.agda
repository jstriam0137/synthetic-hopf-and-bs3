{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashPartialCupCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; _+_; module PlusBis)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Sigma using (Σ-cong-equiv-fst)
import Cubical.Data.FinData.Base as F
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; 0ₖ)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
open import Cubical.HITs.Pushout.Base using (inr)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.ConnectedCoverMapping as M
import HopfInvariantOne.Geometry.ConnectedExternalCupWindow as Window
import HopfInvariantOne.Geometry.SmashMapping as Smash

module At (X Y : Pointed₀) (lo width n : ℕ) (p q : F.Fin n → ℕ)
  (degree : (i : F.Fin n) → p i PlusBis.+' q i ≡ lo + suc width)
  (basis : (i : F.Fin n) → typ Y → EM ℤ/2 (q i))
  (minimum : (i : F.Fin n) → suc lo ≤ p i)
  (connected : isConnected (2 + lo) (typ X)) where
  module C = Window.At (typ Y) lo width n p q degree basis minimum
  module Axis = M.Mapping X C.W (λ w → w (pt Y) ≡ 0ₖ C.d) refl

  -- This is a literal nullhomotopy of the Y-basepoint axis, with
  -- the square at the X-basepoint retained before set truncation.
  AxisNull : (X →∙ C.P) → Type₀
  AxisNull f = Axis.Section (C.Φ ∘∙ f)
  Model = Σ (X →∙ C.P) AxisNull

  module From (normal : C.B.Normalized) (rows : C.RowsComplete) where
    private
      e : (X →∙ C.P) ≃ (X →∙ C.W)
      e = (C.Φ ∘∙_) , C.comparison X connected normal rows
      raw : Model ≃ (X ⋀∙ Y →∙ EM∙ ℤ/2 C.d)
      raw = compEquiv (Σ-cong-equiv-fst {B = Axis.Section} e)
        (compEquiv (isoToEquiv (invIso Axis.split)) (isoToEquiv (Smash.adjunctionIso X Y (EM∙ ℤ/2 C.d))))
    comparison : ST.∥ Model ∥₂ ≃ coHomRed C.d ℤ/2 (X ⋀∙ Y)
    comparison = isoToEquiv (ST.setTruncIso (equivToIso raw))

    realizes : Model → X ⋀∙ Y →∙ EM∙ ℤ/2 C.d
    realizes = raw .fst
    on-representative : (v : Model) → comparison .fst ST.∣ v ∣₂ ≡ ST.∣ realizes v ∣₂
    on-representative v = refl
    on-product : (v : Model) (x : typ X) (y : typ Y)
      → realizes v .fst (inr (x , y)) ≡ C.Φ .fst (v .fst .fst x) y
    on-product v x y = refl
