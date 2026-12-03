{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Serre.DerivedStableExactCouple where

-- Actual derivation at every nonnegative index. Boundaries are j(ker i),
-- so no nonexistent negative layer or nonconstructive lift is introduced.
-- DerivedStableHomology identifies this quotient with ordinary page
-- homology wherever the preceding positive-degree layer is available.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; idGroupEquiv)
open import HopfInvariantOne.Serre.StableExactCouple using (Couple; advance)
open import HopfInvariantOne.Serre.ImageGroups using (module ImageOf)
import HopfInvariantOne.Serre.DerivedStableTriangle as Triangle

record BoundaryData {ℓ : Level} (D E : AbGroup ℓ) (j : AbGroupHom D E)
  (I : ℕ → AbGroup ℓ) (i : (q : ℕ) → AbGroupHom (I (suc q)) (I q))
  (q : ℕ) : Type ℓ where
  field
    boundary : AbGroupHom E (I (suc q))
    boundary-after-layer : (x : D .fst)
      → boundary .fst (j .fst x) ≡ AbGroupStr.0g (I (suc q) .snd)
    step-after-boundary : (x : E .fst)
      → i q .fst (boundary .fst x) ≡ AbGroupStr.0g (I q .snd)
    exact-boundary : (x : E .fst) → isInKer boundary x → isInIm j x
    exact-step : (x : I (suc q) .fst) → isInKer (i q) x → isInIm boundary x

module Construction {r : ℕ} {ℓ : Level} (C : Couple r ℓ) where
  private
    module Old = Couple C
  module Images (N t : ℕ) where
    module I (q : ℕ) = ImageOf (Old.Absolute N (suc q) t)
      (Old.Absolute N q t) (Old.step N q t)

    group : ℕ → AbGroup ℓ
    group = I.group

    step : (q : ℕ) → AbGroupHom (group (suc q)) (group q)
    step q .fst a = I.image q (a .fst)
    step q .snd = makeIsGroupHom
      (λ a b → I.image≡ q (IsGroupHom.pres· (Old.step N q t .snd) (a .fst) (b .fst)))

  module T (N q t : ℕ) = Triangle.Construction C (suc N) q (suc t)

  Absolute : ℕ → ℕ → ℕ → AbGroup ℓ
  Absolute N q t = Images.group (suc N) (suc t) q

  Layer : ℕ → ℕ → ℕ → AbGroup ℓ
  Layer N q t = T.H.Homology N q t

  step : (N q t : ℕ) → AbGroupHom (Absolute N (suc q) t) (Absolute N q t)
  step N q t = Images.step (suc N) (suc t) q

  connecting : (N q t : ℕ) → AbGroupHom (Absolute N q t) (Layer N q t)
  connecting N q t = T.derived-layer N q t

  private
    Data : (N q t u : ℕ) → Type ℓ
    Data N q t = BoundaryData (Absolute N q t) (Layer N q t) (connecting N q t)
      (Images.group (suc (suc N)) (suc t)) (Images.step (suc (suc N)) (suc t))

    raw-data : (N q t : ℕ) → Data N q t (suc (r + suc q))
    raw-data N q t = record
      { boundary = T.derived-boundary N q t
      ; boundary-after-layer = T.derived-boundary-after-layer N q t
      ; step-after-boundary = T.derived-step-after-boundary N q t
      ; exact-boundary = T.derived-exact-boundary N q t
      ; exact-step = T.derived-exact-step N q t
      }

    -- Transport the entire proved boundary triangle, retaining its map,
    -- both zero composites and both exactness assertions together.
    boundary-data : (N q t : ℕ) → Data N q t (advance r q)
    boundary-data N q t = subst (Data N q t) (cong suc (+-suc r q)) (raw-data N q t)

  abstract
    derived : Couple (suc r) ℓ
    derived .Couple.Absolute = Absolute
    derived .Couple.Layer = Layer
    derived .Couple.step = step
    derived .Couple.connecting = connecting
    derived .Couple.inclusion N q t = BoundaryData.boundary (boundary-data N q t)
    derived .Couple.connecting-after-step N q t = T.derived-layer-after-step N q t
    derived .Couple.inclusion-after-connecting N q t = BoundaryData.boundary-after-layer (boundary-data N q t)
    derived .Couple.step-after-inclusion N q t = BoundaryData.step-after-boundary (boundary-data N q t)
    derived .Couple.exact-connecting N q t = T.derived-exact-layer N q t
    derived .Couple.exact-inclusion N q t = BoundaryData.exact-boundary (boundary-data N q t)
    derived .Couple.exact-step N q t = BoundaryData.exact-step (boundary-data N q t)

    actual-image : (N q t : ℕ) → AbGroupEquiv (Absolute N q t) (Couple.Absolute derived N q t)
    actual-image N q t = idGroupEquiv

    actual-quotient : (N q t : ℕ) → AbGroupEquiv (Layer N q t) (Couple.Layer derived N q t)
    actual-quotient N q t = idGroupEquiv

    step-compute : (N q t : ℕ) (x : Absolute N (suc q) t .fst)
      → Couple.step derived N q t .fst (actual-image N (suc q) t .fst .fst x)
        ≡ actual-image N q t .fst .fst (step N q t .fst x)
    step-compute N q t x = refl

    connecting-compute : (N q t : ℕ) (x : Absolute N q t .fst)
      → Couple.connecting derived N q t .fst (actual-image N q t .fst .fst x)
        ≡ actual-quotient N q t .fst .fst (connecting N q t .fst x)
    connecting-compute N q t x = refl

    -- Public computation for the third derived arrow. The change of
    -- Whitehead index is the actual transport used in boundary-data.
    -- Keeping this explicit permits functoriality without unfolding the
    -- abstract derived couple outside this module.
    inclusion-compute : (N q t : ℕ) (x : Layer N q t .fst)
      → Couple.inclusion derived N q t .fst (actual-quotient N q t .fst .fst x)
        ≡ actual-image (suc N) (advance (suc r) q) t .fst .fst
           (subst (λ u → Images.group (suc (suc N)) (suc t) (suc u) .fst)
             (cong suc (+-suc r q)) (T.derived-boundary N q t .fst x))
    inclusion-compute N q t x = sym (fromPathP
      (λ i → BoundaryData.boundary (subst-filler (Data N q t)
               (cong suc (+-suc r q)) (raw-data N q t) i) .fst x))
