{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ExteriorNormalizedComplex where

-- The reduced free bar complex is embedded by its literal tensor words
-- into the actual unnormalized tensor bar. Every face agrees with the
-- actual bar face. Consequently the genuine differential squares to
-- zero, without a stipulated resolution or comparison theorem.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Maybe.Base using (Maybe; nothing; just)
import Cubical.Data.FinData.Base as Fin
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module.Base
open import Cubical.Algebra.Module.Properties
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.TensorProduct
open import Cubical.Algebra.Group.Morphisms
import HopfInvariantOne.Algebra.FreeModule as FM
import HopfInvariantOne.Algebra.ExteriorSquarefreeBasis as Squarefree
import HopfInvariantOne.Algebra.ExteriorNormalizedFaces as Faces
import HopfInvariantOne.Algebra.BarTensorComplex as Bar
import HopfInvariantOne.Algebra.CosimplicialDifferential as Sum
import HopfInvariantOne.Algebra.FreeResolutionComparison as Resolution

module Construction (n : ℕ) where
  module F = Faces.Construction n
  module N = F.N
  module W = F.W
  private
    R = N.P.R
    module RS = RingStr (R .snd)
    module A (q : ℕ) = FM.Construction R (N.Word q)
    module G (q : ℕ) = AbGroupStr (N.At.Group q .snd)

  image : (q : ℕ) → LeftModuleHom (N.At.Free q) (W.B.Object (suc q))
  image q = compLeftModuleHom (N.At.include-linear q)
    (N.P.free-to-bar q .fst .fst , N.P.free-to-bar q .snd)

  retract : (q : ℕ) → LeftModuleHom (W.B.Object (suc q)) (N.At.Free q)
  retract q = compLeftModuleHom
    (N.P.bar-to-free q .fst .fst , N.P.bar-to-free q .snd) (N.At.extract-linear q)

  retract-image : (q : ℕ) (x : N.At.Free q .fst) → retract q .fst (image q .fst x) ≡ x
  retract-image q x = cong (N.At.extract q .fst)
    (secEq (N.P.bar-to-free q .fst) (N.At.include q .fst x)) ∙ N.At.extract-include q x

  image-injective : (q : ℕ) {x y : N.At.Free q .fst}
    → image q .fst x ≡ image q .fst y → x ≡ y
  image-injective q {x} {y} same = sym (retract-image q x) ∙ cong (retract q .fst) same ∙ retract-image q y

  image-basis : (q : ℕ) (w : N.Word q) (r : R .fst)
    → image q .fst (N.At.inclusion q w .fst r) ≡ W.word q r (N.forget q w)
  image-basis q w r = W.fromFree-basis q r (N.forget q w)

  basisValue : (q : ℕ) → Maybe (N.Word q) → N.At.Free q .fst
  basisValue q nothing = G.0g q
  basisValue q (just w) = N.At.generator q w

  private
    value-image : (q : ℕ) (m : Maybe (N.Word q))
      → image q .fst (basisValue q m)
        ≡ _⊗_ {AGr = Ring→AbGroup R} {BGr = W.B.Group q} RS.1r (F.value q m)
    value-image q nothing = IsLeftModuleHom.pres0 (image q .snd)
      ∙ sym (⊗AnnihilR {AGr = Ring→AbGroup R} {BGr = W.B.Group q} RS.1r)
    value-image q (just w) = image-basis q w RS.1r

  faceValue : (q : ℕ) → Fin.Fin (suc (suc q)) → N.Word (suc q) → N.At.Free q .fst
  faceValue q Fin.zero (a , w) = N.At.inclusion q w .fst (Squarefree.monomial n (a .fst))
  faceValue q (Fin.suc i) w = basisValue q (F.tailFace q i w)

  face : (q : ℕ) → Fin.Fin (suc (suc q)) → LeftModuleHom (N.At.Free (suc q)) (N.At.Free q)
  face q i = A.extend (suc q) (N.At.Free q) (faceValue q i)

  face-generator : (q : ℕ) (i : Fin.Fin (suc (suc q))) (w : N.Word (suc q))
    → face q i .fst (N.At.generator (suc q) w) ≡ faceValue q i w
  face-generator q i = A.extend-on-generator (suc q) (N.At.Free q) (faceValue q i)

  face-coefficient : (q : ℕ) (i : Fin.Fin (suc (suc q))) (w : N.Word (suc q)) (r : R .fst)
    → face q i .fst (N.At.inclusion (suc q) w .fst r) ≡ N.At.scalar q r .fst (faceValue q i w)
  face-coefficient q i w r = refl

  private
    generator-image : (q : ℕ) (i : Fin.Fin (suc (suc q))) (w : N.Word (suc q))
      → image q .fst (face q i .fst (N.At.generator (suc q) w))
        ≡ W.B.face (suc q) i .fst (image (suc q) .fst (N.At.generator (suc q) w))
    generator-image q Fin.zero (a , w) = cong (image q .fst) (face-generator q Fin.zero (a , w))
      ∙ image-basis q w (Squarefree.monomial n (a .fst))
      ∙ sym (W.B.face-unit-first (suc q) (F.tensor (suc q) (a , w)))
      ∙ cong (W.B.face (suc q) Fin.zero .fst) (sym (image-basis (suc q) (a , w) RS.1r))
    generator-image q (Fin.suc i) w = cong (image q .fst) (face-generator q (Fin.suc i) w)
      ∙ value-image q (F.tailFace q i w)
      ∙ cong (λ x → _⊗_ {AGr = Ring→AbGroup R} {BGr = W.B.Group q} RS.1r x)
        (sym (F.face-value q i w))
      ∙ cong (W.B.face (suc q) (Fin.suc i) .fst) (sym (image-basis (suc q) w RS.1r))

  face-image : (q : ℕ) (i : Fin.Fin (suc (suc q))) (x : N.At.Free (suc q) .fst)
    → image q .fst (face q i .fst x) ≡ W.B.face (suc q) i .fst (image (suc q) .fst x)
  face-image q i = A.hom-agreement (suc q) (W.B.Object (suc q))
    (compLeftModuleHom (face q i) (image q))
    (compLeftModuleHom (image (suc q)) (W.B.face (suc q) i)) (generator-image q i)

  differential : (q : ℕ) → LeftModuleHom (N.At.Free (suc q)) (N.At.Free q)
  differential q = Bar.LinearSum.sum R (N.At.Free (suc q)) (N.At.Free q) (suc (suc q)) (face q)

  differential-image : (q : ℕ) (x : N.At.Free (suc q) .fst)
    → image q .fst (differential q .fst x) ≡ W.B.differential q .fst (image (suc q) .fst x)
  differential-image q x = Sum.HomSummation.preserves-sum
    (FM.Maps.underlying R {M = N.At.Free q} {N = W.B.Object (suc q)} (image q))
    (suc (suc q)) (λ i → face q i .fst x)
    ∙ Sum.Summation.sum-cong (W.B.Group (suc q)) (suc (suc q))
      (λ i → image q .fst (face q i .fst x))
      (λ i → W.B.face (suc q) i .fst (image (suc q) .fst x)) (λ i → face-image q i x)

  differential-squared : (q : ℕ) (x : N.At.Free (suc (suc q)) .fst)
    → differential q .fst (differential (suc q) .fst x) ≡ G.0g q
  differential-squared q x = image-injective q
    (differential-image q (differential (suc q) .fst x)
      ∙ cong (W.B.differential q .fst) (differential-image (suc q) x)
      ∙ W.B.differential-squared q (image (suc (suc q)) .fst x)
      ∙ sym (IsLeftModuleHom.pres0 (image q .snd)))

  augmentation : LeftModuleHom (N.At.Free zero) N.P.K
  augmentation = compLeftModuleHom (image zero) W.B.augmentation

  augmentation-differential : (x : N.At.Free 1 .fst)
    → augmentation .fst (differential zero .fst x) ≡ LeftModuleStr.0m (N.P.K .snd)
  augmentation-differential x = cong (W.B.augmentation .fst) (differential-image zero x)
    ∙ W.B.augmentation-differential (image 1 .fst x)

  complex : Resolution.FreeComplex R N.P.K N.Word
  complex .Resolution.FreeComplex.differential = differential
  complex .Resolution.FreeComplex.augmentation = augmentation
  complex .Resolution.FreeComplex.differential-squared = differential-squared
  complex .Resolution.FreeComplex.augmentation-differential = augmentation-differential

  embedding : Resolution.ChainMap (Resolution.asComplex complex) W.B.complex
  embedding .Resolution.ChainMap.map = image
  embedding .Resolution.ChainMap.augmentation-square x = refl
  embedding .Resolution.ChainMap.differential-square q x = sym (differential-image q x)
