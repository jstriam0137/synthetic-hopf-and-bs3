{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.BelowCutoffRelativeTriple where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates; Observations; module Stage)
open import HopfInvariantOne.Geometry.FiniteEMShiftedNaturality using (stage-homogeneous)
import HopfInvariantOne.Geometry.ShiftedTowerNaturality as Natural
import HopfInvariantOne.Geometry.RelativeComplexPresentation as Rel
import HopfInvariantOne.Comparison.Homology as H

-- A map of three consecutive observation squares induces a map on the
-- actual relative complex. The middle term retains the specified square.
module At {X Y : Pointed₀} {A B C A′ B′ C′ : EMCoordinates}
  (f : Observations X A) (g : Observations (Stage.next f) B) (j : Observations (Stage.next g) C)
  (f′ : Observations Y A′) (g′ : Observations (Stage.next f′) B′) (j′ : Observations (Stage.next g′) C′)
  (u : X →∙ Y) (v : Stage.next f →∙ Stage.next f′)
  (x : Stage.next g →∙ Stage.next g′) (y : Stage.next j →∙ Stage.next j′)
  (p : u ∘∙ Stage.projection f ≡ Stage.projection f′ ∘∙ v)
  (q : v ∘∙ Stage.projection g ≡ Stage.projection g′ ∘∙ x)
  (e : x ∘∙ Stage.projection j ≡ Stage.projection j′ ∘∙ y) where

  private
    module F = Natural.RelativeSquare (Stage.projection g) (Stage.projection f)
      (Stage.projection g′) (Stage.projection f′) x v u q p
    module G = Natural.RelativeSquare (Stage.projection j) (Stage.projection g)
      (Stage.projection j′) (Stage.projection g′) y x v e q

  map : (n : ℕ) → H.ChainMap (Rel.At.source f g j n) (Rel.At.source f′ g′ j′ n)
  H.ChainMap.onIncoming (map n) = F.Second.onFiber (2 + n)
  H.ChainMap.onMiddle (map n) = F.First.onFiber (suc n)
  H.ChainMap.onOutgoing (map n) = G.First.onFiber n
  H.ChainMap.incoming-square (map n) = F.relative-first-natural (stage-homogeneous g′) (suc n)
  H.ChainMap.outgoing-square (map n) = G.relative-first-natural (stage-homogeneous j′) n
