{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EtaStarCoordinates where

-- The two relevant cohomology groups of the bracket cone are one
-- dimensional. On the Moore subcomplex test only degree 61 can remain.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Data.Nat using (ℕ; suc; _+_; discreteℕ)
open import Cubical.Data.Nat.Order using (<→≢)
open import Cubical.Relation.Nullary using (¬_; yes; no)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomHom∙; 0ₕ∙)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
import HopfInvariantOne.Geometry.TwoCellCohomologySupport as Cells
import SeparatedCells
open SeparatedCells using (H)
import EtaStarCone

module At {m : ℕ} {X : Pointed₀} (u : S₊∙ 53 →∙ X) (a : S₊∙ 60 →∙ S₊∙ 53)
  (h : S₊∙ (3 + m) →∙ S₊∙ 60) where
  module E = EtaStarCone.Level.At u a h
  open E using (g; C; Moore; module Cone; T; extension; coextension; projection; Left; Right)
  private
    module Coordinates = SeparatedCells.Cone 58 51 g (6 , refl)
    module Support = Cells.At 59 52 g

  abstract
    bottom : isEquiv (coHomFun∙ {G = ℤ/2} 53 Cone.quotient)
    bottom = Coordinates.bottom

    top : isEquiv (coHomFun∙ {G = ℤ/2} 61 projection)
    top = Coordinates.top

    first : (p : Left) (x : H 53 X) →
      coHomFun∙ 53 Cone.quotient (coHomFun∙ 53 (extension p) x) ≡ coHomFun∙ 53 u x
    first p x = Exact.Functor.compose ℤ/2 53 Cone.quotient (extension p) x
      ∙ cong (λ z → coHomFun∙ 53 z x) (E.extends p)

    second : (x : H 61 C) → ¬ (x ≡ 0ₕ∙ 61) →
      x ≡ coHomFun∙ 61 projection ST.∣ Sphere.Initial.fundamental 60 ∣₂
    second = Coordinates.generator

    projects : (r : Right) (x : H 61 (S₊∙ 61)) →
      coHomFun∙ 61 (coextension r) (coHomFun∙ 61 projection x) ≡ coHomFun∙ 61 (suspMap (2 + m) h) x
    projects r x = Exact.Functor.compose ℤ/2 61 (coextension r) projection x
      ∙ cong (λ z → coHomFun∙ 61 z x) (E.projects r)

    off : (d : ℕ) → ¬ (2 + d ≡ 61) → ¬ (2 + d ≡ 53) →
      (x : H (2 + d) C) → x ≡ 0ₕ∙ (2 + d)
    off d high low = Support.vanishes d (λ p → high (cong suc p)) low

    on-Moore : (d : ℕ) → ¬ (2 + d ≡ 61) →
      (x : H (2 + d) C) → coHomFun∙ (2 + d) T x ≡ 0ₕ∙ (2 + d)
    on-Moore d high x with discreteℕ (2 + d) 60
    ... | no low = Cells.At.vanishes 59 59 EtaStarCone.two d (λ p → high (cong suc p)) low
      (coHomFun∙ (2 + d) T x)
    ... | yes eq = cong (coHomFun∙ (2 + d) T) (off d high (λ p → <→≢ (6 , refl) (sym p ∙ eq)) x)
      ∙ IsGroupHom.pres1 (snd (coHomHom∙ {G = ℤ/2} (2 + d) T))
