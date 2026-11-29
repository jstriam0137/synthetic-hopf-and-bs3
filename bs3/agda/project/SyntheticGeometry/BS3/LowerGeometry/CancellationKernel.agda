{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.LowerGeometry.CancellationKernel where

-- Full loop-target cancellation for the constructed antipode.  The
-- connectedness hypothesis supplies only the necessary mere rebasing;
-- all chamber and higher-loop comparisons are retained before truncation.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Transport
open import Cubical.Foundations.Univalence
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (Bool; true; false; if_then_else_)
open import Cubical.Data.Sigma
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω; EH)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as T
import Cubical.HITs.Pushout as PO
import Cubical.HITs.S1 as C
import SyntheticGeometry.Cellular.FlagPresentation as P
import SyntheticGeometry.Cellular.CirclePairing as CP
import SyntheticGeometry.Octahedral.SignedFlags as S
import SyntheticGeometry.Octahedral.FlagCoordinates as F
import SyntheticGeometry.Octahedral.ChamberSpikeCoordinates as Chart
import SyntheticGeometry.Octahedral.NumericPresentation as N
import SyntheticGeometry.BS3.Octahedral.MovingSpikes as M
import SyntheticGeometry.BS3.Octahedral.SignedAntipode as Anti
import SyntheticGeometry.BS3.LowerGeometry.AntipodeCoordinates as A

private
  variable ℓ ℓ' : Level

-- Naturality for arbitrary coefficient functions, including the whole
-- cone matching path.  There is no discreteness assumption on targets.
wave-natural : {Y : Type ℓ} {Z : Type ℓ'} (f : Y → Z) {y : Y}
  (u : Path (y ≡ y) refl refl) (theta : C.S¹)
  → cong f (CP.wave u theta) ≡ CP.wave (cong (cong f) u) theta
wave-natural f u C.base = refl
wave-natural f u (C.loop i) = refl

choice-natural : {Y : Type ℓ} {Z : Type ℓ'} (f : Y → Z) {y : Y}
  (u : Path (y ≡ y) refl refl) (b : Bool)
  → cong (cong f) (if b then u else refl)
    ≡ (if b then cong (cong f) u else refl)
choice-natural f u true = refl
choice-natural f u false = refl

spike-natural : (Q : P.Presentation ℓ) (select : P.Presentation.Triangle Q → Bool)
  {Y : Type ℓ'} {Z : Type ℓ'} (f : Y → Z) (y : Y) (u : Path (y ≡ y) refl refl)
  → f ∘ M.spike Q select (y , u)
    ≡ M.spike Q select (f y , cong (cong f) u)
spike-natural Q select f y u = funExt hom
  where
  hom : (x : P.Realization Q)
    → f (M.spike Q select (y , u) x)
      ≡ M.spike Q select (f y , cong (cong f) u) x
  hom (PO.inl _) = refl
  hom (PO.inr _) = refl
  hom (PO.push (t , theta) i) j =
    (wave-natural f (if select t then u else refl) theta
      ∙ cong (λ v → CP.wave v theta) (choice-natural f u (select t))) j i

invert-three : {V : Type ℓ} {v : V}
  (u : Path (Path (v ≡ v) refl refl) refl refl)
  → cong (cong sym) u ≡ sym u
invert-three {V = V} {v = v} u = middle ∙ sym (sym≡cong-sym u)
  where
  H : (p : Path (v ≡ v) refl refl) → cong sym p ≡ sym p
  H p = sym (sym≡cong-sym p)
  h = H refl
  natural : cong (cong sym) u ∙ h ≡ h ∙ cong sym u
  natural = Square→compPath (λ i j → H (u i) j)
  middle : cong (cong sym) u ≡ cong sym u
  middle = invEq (congEquiv (compPathrEquiv h))
    (natural ∙ EH {A = (V , v)} 1 h (cong sym u))

