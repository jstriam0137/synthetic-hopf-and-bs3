{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ExteriorNormalizedResolution where

-- The actual normalized free bar complex is an augmented resolution.
-- Every cycle lift is supplied by the explicit nonempty-coefficient
-- homotopy. The contraction is proved first on the actual squarefree
-- F₂ basis and then on every element by its established basis theorem.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module.Base
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.ExteriorTensorBasis as E
import HopfInvariantOne.Algebra.ExteriorFreeAugmentation as Augmentation
import HopfInvariantOne.Algebra.ExteriorSquarefreeBasis as Squarefree
import HopfInvariantOne.Algebra.ExteriorSquarefreeProduct as Product
import HopfInvariantOne.Algebra.ExteriorCoefficientBasis as Basis
import HopfInvariantOne.Algebra.ExteriorNormalizedHomotopyFaces as HomotopyFaces
import HopfInvariantOne.Algebra.FreeModule as FM
import HopfInvariantOne.Algebra.FreeResolutionComparison as Resolution
import HopfInvariantOne.Algebra.FreeResolutionHomotopy as Characteristic

module Construction (n : ℕ) where
  module HF = HomotopyFaces.Construction n
  module H = HF.H
  module C = HF.C
  module N = HF.N

  R : Ring ℓ-zero
  R = N.P.R
  K : LeftModule R ℓ-zero
  K = N.P.K
  Index : ℕ → Type₀
  Index = N.Word

  private
    module RS = RingStr (R .snd)
    module F₂ = CommRingStr (BoolCR .snd)
    module G (q : ℕ) = AbGroupStr (N.At.Group q .snd)
    module Char = Characteristic.CharacteristicTwo R (E.two-zero n)

    d : (q : ℕ) → AbGroupHom (N.At.Group (suc q)) (N.At.Group q)
    d q = FM.Maps.underlying R {M = N.At.Free (suc q)} {N = N.At.Free q} (C.differential q)
    ε : AbGroupHom (N.At.Group zero) AC.Scalars
    ε = FM.Maps.underlying R {M = N.At.Free zero} {N = K} C.augmentation

    dh : (q : ℕ) → AbGroupHom (N.At.Group q) (N.At.Group q)
    dh q = compGroupHom (H.homotopy q) (d q)
    hd : (q : ℕ) → AbGroupHom (N.At.Group (suc q)) (N.At.Group (suc q))
    hd q = compGroupHom (d q) (H.homotopy q)

    PositiveIdentity : (q : ℕ) → N.At.Group (suc q) .fst → Type₀
    PositiveIdentity q x = G._+_ (suc q) (dh (suc q) .fst x) (hd q .fst x) ≡ x

    positive-unit : (q : ℕ) (w : N.Word (suc q)) → PositiveIdentity q (N.At.generator (suc q) w)
    positive-unit q w = cong₂ (G._+_ (suc q))
      (cong (d (suc q) .fst) (H.on-unit (suc q) w) ∙ IsGroupHom.pres1 (d (suc q) .snd))
      (HF.unit-positive q w) ∙ G.+IdL (suc q) (N.At.generator (suc q) w)

    positive-nonempty : (q : ℕ) (w : N.Word (suc q)) (a : Product.Nonempty n)
      → PositiveIdentity q (N.At.inclusion (suc q) w .fst (Squarefree.monomial n (a .fst)))
    positive-nonempty q w a = cong (λ z → G._+_ (suc q) z y) (HF.nonempty-positive q w a)
      ∙ sym (G.+Assoc (suc q) x y y)
      ∙ cong (G._+_ (suc q) x) (Char.double-zero (N.At.Free (suc q)) y)
      ∙ G.+IdR (suc q) x
      where
      x = N.At.inclusion (suc q) w .fst (Squarefree.monomial n (a .fst))
      y = hd q .fst x

    mask-unit : (m : Squarefree.Mask n) → Product.isEmpty n m ≡ true → Squarefree.monomial n m ≡ RS.1r
    mask-unit m emptyProof = cong (Squarefree.monomial n) (Product.empty-characterization n m emptyProof)
      ∙ Product.empty-monomial n

    positive-basis : (q : ℕ) (w : N.Word (suc q)) (m : Squarefree.Mask n)
      → PositiveIdentity q (N.At.inclusion (suc q) w .fst (Squarefree.monomial n m))
    positive-basis q w m = cases (Product.isEmpty n m) refl
      where
      cases : (b : Bool) → Product.isEmpty n m ≡ b
        → PositiveIdentity q (N.At.inclusion (suc q) w .fst (Squarefree.monomial n m))
      cases false same = positive-nonempty q w (m , same)
      cases true same = subst (λ r → PositiveIdentity q (N.At.inclusion (suc q) w .fst r))
        (sym (mask-unit m same)) (positive-unit q w)

  contraction-positive : (q : ℕ) (x : N.At.Free (suc q) .fst)
    → G._+_ (suc q) (C.differential (suc q) .fst (H.homotopy (suc q) .fst x))
        (H.homotopy q .fst (C.differential q .fst x)) ≡ x
  contraction-positive q = Basis.Construction.Free.hom-agreement n (N.Word (suc q)) (N.At.Group (suc q))
    (addGroupHom (N.At.Group (suc q)) (N.At.Group (suc q)) (dh (suc q)) (hd q))
    idGroupHom (positive-basis q)

  initial : AbGroupHom AC.Scalars (N.At.Group zero)
  initial = compGroupHom
    (Augmentation.ring-unit n .fst , makeIsGroupHom (IsCommRingHom.pres+ (Augmentation.ring-unit n .snd)))
    (N.At.inclusion zero tt)

  augmentation-basis : (r : R .fst)
    → C.augmentation .fst (N.At.inclusion zero tt .fst r) ≡ Augmentation.ring-augmentation n .fst r
  augmentation-basis r = cong (C.W.B.augmentation .fst) (C.image-basis zero tt r)
    ∙ F₂.·IdR (Augmentation.ring-augmentation n .fst r)

  initial-section : (b : Bool) → C.augmentation .fst (initial .fst b) ≡ b
  initial-section b = augmentation-basis (Augmentation.ring-unit n .fst b) ∙ Augmentation.ring-section n b

  private
    initial-unit : initial .fst true ≡ N.At.generator zero tt
    initial-unit = cong (N.At.inclusion zero tt .fst) (IsCommRingHom.pres1 (Augmentation.ring-unit n .snd))

    ZeroIdentity : N.At.Group zero .fst → Type₀
    ZeroIdentity x = dh zero .fst x ≡ G._+_ zero x (initial .fst (ε .fst x))

    zero-unit : ZeroIdentity (N.At.generator zero tt)
    zero-unit = cong (d zero .fst) (H.on-unit zero tt) ∙ IsGroupHom.pres1 (d zero .snd)
      ∙ sym (cong (G._+_ zero (N.At.generator zero tt))
        (cong (initial .fst) (augmentation-basis RS.1r ∙ IsCommRingHom.pres1 (Augmentation.ring-augmentation n .snd))
          ∙ initial-unit) ∙ Char.double-zero (N.At.Free zero) (N.At.generator zero tt))

    zero-nonempty : (a : Product.Nonempty n)
      → ZeroIdentity (N.At.inclusion zero tt .fst (Squarefree.monomial n (a .fst)))
    zero-nonempty a = HF.nonempty-zero a ∙ sym
      (cong (G._+_ zero x) (cong (initial .fst)
        (augmentation-basis (Squarefree.monomial n (a .fst))
          ∙ Product.augmentation-monomial n (a .fst) ∙ a .snd)
        ∙ IsGroupHom.pres1 (initial .snd)) ∙ G.+IdR zero x)
      where
      x = N.At.inclusion zero tt .fst (Squarefree.monomial n (a .fst))

    zero-basis : (w : N.Word zero) (m : Squarefree.Mask n)
      → ZeroIdentity (N.At.inclusion zero w .fst (Squarefree.monomial n m))
    zero-basis tt m = cases (Product.isEmpty n m) refl
      where
      cases : (b : Bool) → Product.isEmpty n m ≡ b
        → ZeroIdentity (N.At.inclusion zero tt .fst (Squarefree.monomial n m))
      cases false same = zero-nonempty (m , same)
      cases true same = subst (λ r → ZeroIdentity (N.At.inclusion zero tt .fst r))
        (sym (mask-unit m same)) zero-unit

  contraction-zero : (x : N.At.Free zero .fst)
    → C.differential zero .fst (H.homotopy zero .fst x)
      ≡ G._+_ zero x (initial .fst (C.augmentation .fst x))
  contraction-zero = Basis.Construction.Free.hom-agreement n (N.Word zero) (N.At.Group zero)
    (dh zero) (addGroupHom (N.At.Group zero) (N.At.Group zero) idGroupHom (compGroupHom ε initial)) zero-basis

  complex : Resolution.FreeComplex R K Index
  complex = C.complex
  augmented-complex : Resolution.AugmentedComplex R K
  augmented-complex = Resolution.asComplex complex

  cycle-lift : (q : ℕ) (x : N.At.Free q .fst)
    → Resolution.Closed.Cycle augmented-complex q x → N.At.Free (suc q) .fst
  cycle-lift q x closed = H.homotopy q .fst x

  cycle-lift-law : (q : ℕ) (x : N.At.Free q .fst) (closed : Resolution.Closed.Cycle augmented-complex q x)
    → C.differential q .fst (cycle-lift q x closed) ≡ x
  cycle-lift-law zero x closed = contraction-zero x
    ∙ cong (G._+_ zero x) (cong (initial .fst) closed ∙ IsGroupHom.pres1 (initial .snd)) ∙ G.+IdR zero x
  cycle-lift-law (suc q) x closed = sym (G.+IdR (suc q) (dh (suc q) .fst x))
    ∙ cong (G._+_ (suc q) (dh (suc q) .fst x))
      (sym (cong (H.homotopy q .fst) closed ∙ IsGroupHom.pres1 (H.homotopy q .snd)))
    ∙ contraction-positive q x

  splitting : Resolution.Splitting augmented-complex
  splitting .Resolution.Splitting.choose-zero = initial .fst
  splitting .Resolution.Splitting.covers-zero = initial-section
  splitting .Resolution.Splitting.choose-cycle = cycle-lift
  splitting .Resolution.Splitting.covers-cycle = cycle-lift-law
