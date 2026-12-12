{-# OPTIONS --safe --cubical --guardedness --syntactic-equality=1 #-}
module MixedAxisPrimitive where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (retEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sum.Base using (_⊎_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.Base using (Group; GroupStr)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (invGroupEquiv; compGroupHom; GroupEquiv→GroupHom)
import JamesQuadraticCollapse as J

-- Pull a character across an equivalence. Its value at the image is still
-- one, so in any normalized integer chart that image is a signed generator.
abstract
  primitive-image : (G H : Group ℓ-zero) (e : GroupEquiv G H)
    (c : fst G) (χ : GroupHom G ℤGroup) → χ .fst c ≡ pos 1 →
    (d : GroupIso H ℤGroup) (a : fst H) → Iso.fun (fst d) a ≡ pos 1 →
    (e .fst .fst c ≡ a) ⊎ (e .fst .fst c ≡ GroupStr.inv (snd H) a)
  primitive-image G H e c χ unit d a p =
    J.Primitive.sign H d a (e .fst .fst c)
      (cong (Iso.inv (fst d)) (sym p) ∙ Iso.ret (fst d) a)
      (compGroupHom (GroupEquiv→GroupHom (invGroupEquiv e)) χ)
      (cong (fst χ) (retEq (fst e) c) ∙ unit)
