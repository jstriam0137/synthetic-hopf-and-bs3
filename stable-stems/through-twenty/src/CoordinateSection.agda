{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module CoordinateSection where

-- A section of a single coordinate, retaining the chosen map.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Fin.Properties using (discreteFin; isSetFin)
open import Cubical.Relation.Nullary using (yes; no; ¬_; Dec)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import HopfInvariantOne.Geometry.FiniteEMTower using (evaluation)
import HopfInvariantOne.Geometry.SphereFundamentalCross as Sphere
open import FreeSteenrodLayer using (module Layer)
open import SteenrodChains using (Profile)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import Cubical.HITs.PropositionalTruncation as T
import AdamsDoubleReadout as Read

module At (P : Profile) (b : ℕ) (j : Layer.Idx P b) where
  private
    module E = Layer P b using (L; coordinates; Idx; at; m; factors; fundamental; reads)
    k = E.m j
    module S = Sphere.Top (suc k)

  module Axis (X : Pointed₀) (a : X →∙ E.factors j) where
    Maps : E.Idx → Type
    Maps i = X →∙ E.factors i
    choose : (i : E.Idx) → Dec (j ≡ i) → Maps i
    choose i (yes p) = subst Maps p a
    choose i (no _) = const∙ _ _
    coords : (i : E.Idx) → Maps i
    coords i = choose i (discreteFin j i)
    g = evaluation {L = E.coordinates} coords
    read : (t : Dec (j ≡ j)) → choose j t ≡ a
    read (yes p) = cong (λ z → subst Maps z a) (isSetFin j j p refl) ∙ substRefl {B = Maps} _
    read (no h) = Empty.rec (h refl)

    identity : coHomFun∙ (suc k) g (E.fundamental (fst j)) ≡ ST.∣ a ∣₂
    identity = cong (coHomFun∙ (suc k) g) (E.reads j)
      ∙ cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM (suc k)) (cong fst (read (discreteFin j j))))

  abstract
    realize : {X : Pointed₀} (x : coHomRed (suc k) ℤ/2 X) →
      T.∥ Σ[ v ∈ (X →∙ E.L) ] coHomFun∙ (suc k) v (E.fundamental (fst j)) ≡ x ∥₁
    realize {X} = ST.elim (λ _ → isProp→isSet T.squash₁)
      (λ a → T.∣ Axis.g X a , Axis.identity X a ∣₁)

    hit : T.∥ Σ[ v ∈ (S₊∙ (suc k) →∙ E.L) ]
      ¬ (coHomFun∙ (suc k) v (E.fundamental (fst j)) ≡ 0ₕ∙ (suc k)) ∥₁
    hit = T.map (λ { (v , p) → v , λ e → S.nonzero (sym p ∙ e) }) (realize S.generator)
