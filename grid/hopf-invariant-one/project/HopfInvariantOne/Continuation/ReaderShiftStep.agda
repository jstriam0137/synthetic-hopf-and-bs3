{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.ReaderShiftStep where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Transport using (substCommSlice)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; idGroupEquiv)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω^_; Ω^→)
import Cubical.Homotopy.Group.LES as LES
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.CanonicalLoopLES using (πAbMap-compose-point)
open import HopfInvariantOne.Geometry.LoopPointwiseHomotopy using (map-identity-point)
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as E
import HopfInvariantOne.Geometry.IteratedLoopHomotopyShift as Abs
import HopfInvariantOne.Geometry.IteratedLoopShiftNaturality as Nat
import HopfInvariantOne.Geometry.RelativeLoopedProjectionSquare as Rel
import HopfInvariantOne.Geometry.RelativeLoopShift as Fiber

private
  Π : Pointed₀ → ℕ → Type₀
  Π X n = πAb n X .fst
  back : {A B : Pointed₀} (r : ℕ) (f : A →∙ B) → fiber∙ (Ω^→ r f) →∙ (Ω^ r) (fiber∙ f)
  back r f = ≃∙map (Fiber.fiber-loop-equivalence r f)
  bare : {A B : Pointed₀} (f : A →∙ B) → fiber∙ (Ω→ f) →∙ Ω (fiber∙ f)
  bare f = Iso.inv (LES.ΩFibreIso f) , LES.ΩFibreIso⁻∙ f
  unroll : {A B : Pointed₀} (f : A →∙ B) → back 1 f ≡ bare f
  unroll f = cong (_∘∙ bare f) (E.loop-identity (fiber∙ f)) ∙ ∘∙-idʳ (bare f)
  one : (n : ℕ) (X : Pointed₀) (x : Π (Ω X) n) → Abs.iterated 1 n X .fst .fst x ≡ Abs.one n X .fst .fst x
  one n X x = cong (λ (z : AbGroupEquiv (πAb n (Ω X)) (πAb (suc n) X)) → z .fst .fst x)
    (transportRefl (compGroupEquiv (Abs.one n X) idGroupEquiv))

relative : {A B : Pointed₀} (r n : ℕ) (f : A →∙ B) → Π (fiber∙ (Ω^→ r f)) n → Π (fiber∙ f) (r + n)
relative r n f = Rel.At.relative r n f .fst .fst

abstract
  base : {A B : Pointed₀} (n : ℕ) (f : A →∙ B) (x : Π (fiber∙ f) n) → relative 0 n f x ≡ x
  base n f x = map-identity-point n (fiber∙ f) x

  step : {A B : Pointed₀} (r n : ℕ) (f : A →∙ B) (x : Π (fiber∙ (Ω^→ (suc r) f)) n) →
    relative (suc r) n f x ≡ subst (Π (fiber∙ f)) (+-suc r n) (relative r (suc n) f (relative 1 n (Ω^→ r f) x))
  step {A} {B} r n f x = sym (substCommSlice
      (λ d → AbGroupEquiv (πAb n ((Ω^ (suc r)) F)) (πAb d F)) (Π F)
      (λ d h → h .fst .fst z) (+-suc r n) composite)
    ∙ cong (subst (Π F) (+-suc r n)) (cong (Abs.iterated r (suc n) F .fst .fst)
      (cong (Abs.one n ((Ω^ r) F) .fst .fst) (πAbMap-compose-point n (Ω→ b) (bare g) x)
       ∙ sym (Nat.one-natural-point n b y)
       ∙ cong (πAbMap (suc n) b .fst) (sym (one n G y)
           ∙ cong (λ a → Abs.iterated 1 n G .fst .fst (πAbMap n a .fst x)) (sym (unroll g)))))
    where
    F : Pointed₀
    F = fiber∙ f
    g : (Ω^ r) A →∙ (Ω^ r) B
    g = Ω^→ r f
    G : Pointed₀
    G = fiber∙ g
    b : G →∙ (Ω^ r) F
    b = back r f
    y : Π (Ω G) n
    y = πAbMap n (bare g) .fst x
    z : Π ((Ω^ (suc r)) F) n
    z = πAbMap n (back (suc r) f) .fst x
    composite : AbGroupEquiv (πAb n ((Ω^ (suc r)) F)) (πAb (r + suc n) F)
    composite = compGroupEquiv (Abs.one n ((Ω^ r) F)) (Abs.iterated r (suc n) F)
