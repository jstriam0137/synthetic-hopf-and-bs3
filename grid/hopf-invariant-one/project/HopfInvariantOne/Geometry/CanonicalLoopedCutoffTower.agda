{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.CanonicalLoopedCutoffTower where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-zero; +-suc)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp.Properties using (ΩSuspAdjointIso)
open import Cubical.Homotopy.Loopspace using (Ω^_; Ω^→)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.CanonicalLoopedAdamsStage as Stage
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.CanonicalSphereAdamsTower as Sphere

-- Repeated adjunction of the identity on the suspended positive sphere.
sphere-unit : (r d : ℕ) → S₊∙ (suc d) →∙ (Ω^ r) (S₊∙ (suc (d + r)))
sphere-unit zero d = subst (λ q → S₊∙ (suc d) →∙ S₊∙ (suc q)) (sym (+-zero d)) (idfun∙ _)
sphere-unit (suc r) d = subst (λ q → S₊∙ (suc d) →∙ (Ω^ (suc r)) (S₊∙ (suc q)))
  (sym (+-suc d r)) (Iso.inv ΩSuspAdjointIso (sphere-unit r (suc d)))

module Window (base r w v : ℕ) (room : w ≤ base) (room' : v ≤ base + r) (narrow : v ≤ w) where
  private
    module S = Stages.Window base w room using (Layer; Tower)
    module T = Stages.Window (base + r) v room' using (Layer; Tower)
    module Compare = Stage.Window base r w v room room' narrow

  Map : (h : ℕ) {X Y : Pointed₀} (s : S.Tower h X) (t : T.Tower h Y) (u : X →∙ (Ω^ r) Y) → Type₀
  Map zero s t u = Unit
  Map (suc h) (s , ss) (t , ts) u = Σ[ f ∈ (S.Layer.S.next s →∙ (Ω^ r) (T.Layer.S.next t)) ]
    ((Ω^→ r (T.Layer.S.projection t) ∘∙ f ≡ u ∘∙ S.Layer.S.projection s) × Map h ss ts f)

  compare : (h : ℕ) {X Y : Pointed₀} (s : S.Tower h X) (t : T.Tower h Y) (u : X →∙ (Ω^ r) Y)
    → PT.∥ Map h s t u ∥₁
  compare zero s t u = PT.∣ tt ∣₁
  compare (suc h) (s , ss) (t , ts) u = PT.rec PT.squash₁
    (λ { (f , square) → PT.map (λ tail → f , square , tail) (compare h ss ts f) })
    (Compare.At.choose s t u)

  private
    module A = Sphere.Window.At base w room 5 using (first; module I)
    module B = Sphere.Window.At (base + r) v room' 5 using (first; continuation; module I)
  Source = S.Tower 5 A.I.S.next
  Target = T.Tower 5 B.I.S.next
  bottom = sphere-unit r (6 + base)

  compare-spheres : (s : Source) (t : Target) → PT.∥ Map 6 (A.first , s) (B.first , t) bottom ∥₁
  compare-spheres s t = compare 6 (A.first , s) (B.first , t) bottom

  target-over : (s : Source) → PT.∥ Σ[ t ∈ Target ] Map 6 (A.first , s) (B.first , t) bottom ∥₁
  target-over s = PT.rec PT.squash₁ (λ t → PT.map (t ,_) (compare-spheres s t)) B.continuation
