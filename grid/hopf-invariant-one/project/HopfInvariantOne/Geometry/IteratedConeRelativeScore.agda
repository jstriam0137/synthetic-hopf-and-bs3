{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.IteratedConeRelativeScore where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Path using (flipSquare)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
import HopfInvariantOne.Geometry.ConeLoopRepresentativeTransposition as One
import HopfInvariantOne.Geometry.IteratedCofiberCounit as L
import HopfInvariantOne.Geometry.RelativeLoopShift as Fiber
import HopfInvariantOne.Geometry.CofiberCogapConnectivity as CG

module Step {A B P : Pointed₀} (f : A →∙ B) (u : fiber∙ f →∙ Ω P) where
  shift : fiber∙ (Ω→ f) →∙ Ω (Ω P)
  shift = Ω→ u ∘∙ ≃∙map (Fiber.fiber-loop-equivalence 1 f)
  signed : fiber∙ (Ω→ f) →∙ Ω (Ω P)
  signed = (flipSquare , refl) ∘∙ shift

shift signed : {A B P : Pointed₀} (r : ℕ) (f : A →∙ B) →
  (fiber∙ f →∙ Ω P) → fiber∙ (L.loopArrow r f) →∙ Ω (L.loopObject r P)
shift zero f u = u
shift (suc r) f u = shift r (Ω→ f) (Step.shift f u)
signed zero f u = u
signed (suc r) f u = signed r (Ω→ f) (Step.signed f u)

module At {A B P : Pointed₀} (f : A →∙ B) (q : B →∙ P) (h : q ∘∙ f ≡ const∙ A P) where
  score : (r : ℕ) → fiber∙ (L.loopArrow r f) →∙ Ω (L.loopObject r P)
  score r = Ω→ (L.iterated-extension r f q h) ∘∙ CG.Cogap.relative-loop (L.loopArrow r f)

computes : {A B P : Pointed₀} (r : ℕ) (f : A →∙ B) (q : B →∙ P) (h : q ∘∙ f ≡ const∙ A P) →
  At.score f q h r ≡ signed r f (At.score f q h 0)
computes zero f q h = refl
computes (suc r) f q h = computes r (Ω→ f) (Ω→ q) (L.OneStep.looped-null f q h)
  ∙ cong (signed r (Ω→ f)) (One.comparison f q h)
