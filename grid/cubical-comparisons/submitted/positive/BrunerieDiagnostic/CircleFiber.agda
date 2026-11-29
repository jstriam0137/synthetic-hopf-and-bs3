{-# OPTIONS --safe --cubical --lossy-unification #-}
module BrunerieDiagnostic.CircleFiber where

-- A genuine topological bridge, adapted from the argument in upstream
-- Cubical.Homotopy.Group.Pi3S2: a groupoid homotopy fibre has trivial pi2
-- and pi3, so the ACTUAL map p induces a pi3 group equivalence.
-- No Hopf-map comparison or pi3 isomorphism is assumed as an input.
-- Upstream Cubical is MIT licensed; its license is retained in the package.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import Cubical.HITs.SetTruncation using (∣_∣₂; elim; isSetPathImplicit)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.LES
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Exact
open import Cubical.Algebra.Group.Instances.Unit

module GroupoidFiber {A B : Pointed₀} (p : A →∙ B)
  (fiber-is-groupoid : isGroupoid (fiber (fst p) (pt B))) where

  pi2-fiber-contractible : isContr (π 2 (πLES.fib p))
  pi2-fiber-contractible =
    ∣ refl ∣₂ , elim (λ _ → isSetPathImplicit)
      (λ q → cong ∣_∣₂ (fiber-is-groupoid _ _ _ _ refl q))

  pi3-fiber-contractible : isContr (π 3 (πLES.fib p))
  pi3-fiber-contractible =
    ∣ refl ∣₂ , elim (λ _ → isSetPathImplicit)
      (λ q → cong ∣_∣₂
        (isOfHLevelSuc 3 fiber-is-groupoid _ _ _ _ _ _ refl q))

  pi3-loop-map-is-equivalence : isEquiv (fst (πLES.A→B p 2))
  pi3-loop-map-is-equivalence =
    SES→isEquiv
      (isContr→≡UnitGroup pi3-fiber-contractible)
      (isContr→≡UnitGroup pi2-fiber-contractible)
      (πLES.fib→A p 2)
      (πLES.A→B p 2)
      (πLES.B→fib p 1)
      (πLES.Ker-A→B⊂Im-fib→A p 2)
      (πLES.Ker-B→fib⊂Im-A→B p 1)

  pi3-loop-group-equivalence : GroupEquiv (πGr 2 A) (πGr 2 B)
  fst (fst pi3-loop-group-equivalence) = fst (πLES.A→B p 2)
  snd (fst pi3-loop-group-equivalence) = pi3-loop-map-is-equivalence
  snd pi3-loop-group-equivalence = snd (πLES.A→B p 2)

  pi3-sphere-map-is-equivalence : isEquiv (fst (π'∘∙Hom 2 p))
  pi3-sphere-map-is-equivalence =
    transport (λ i → isEquiv (fst (π∘∙A→B-PathP 2 p i)))
      pi3-loop-map-is-equivalence

  pi3-sphere-group-equivalence : GroupEquiv (π'Gr 2 A) (π'Gr 2 B)
  fst (fst pi3-sphere-group-equivalence) = fst (π'∘∙Hom 2 p)
  snd (fst pi3-sphere-group-equivalence) = pi3-sphere-map-is-equivalence
  snd pi3-sphere-group-equivalence = snd (π'∘∙Hom 2 p)

