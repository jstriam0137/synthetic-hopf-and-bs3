{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.HopfFromAgreement where

-- The literal original quaternionic multiplication is retained.  Its
-- product comparison with loops derives the associator used in the next
-- Cayley--Dickson mixed cell, and identifies the exact resulting Hopf map.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙; ptSn)
import Cubical.HITs.Susp as S
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.BS3.OctonionicHopf as Octonionic
import SyntheticGeometry.BS3.Selected.HopfStage as Stage
import SyntheticGeometry.BS3.Selected.CayleyDicksonAttachment as Attaching

module Construction {ℓ : Level} (B : Pointed ℓ) (e : S₊∙ 3 ≃∙ Ω B) where
  module Source = Attaching.Construction B e using (Product; Null; product-from-null)
  open Source using (Product; Null) public

  Associative : Type₀
  Associative = (x y z : S₊ 3)
    → Stage.sphere3-multiply (Stage.sphere3-multiply x y) z
      ≡ Stage.sphere3-multiply x (Stage.sphere3-multiply y z)

  associator : Product → Associative
  associator p x y z = isoFunInjective (equivToIso (e .fst)) _ _
    (p (Stage.sphere3-multiply x y) z
      ∙ cong (_∙ e .fst .fst z) (p x y)
      ∙ sym (assoc (e .fst .fst x) (e .fst .fst y) (e .fst .fst z))
      ∙ cong (e .fst .fst x ∙_) (sym (p y z))
      ∙ sym (p x (Stage.sphere3-multiply y z)))

  module Build (p : Product) (a : Associative) = Octonionic.Construction B e
    Stage.sphere3-multiply Stage.sphere3-unit-left Stage.sphere3-unit-right p a
    using (octonion-product; octonion-left-unit; octonion-right-unit;
      Family; total; projection; base-fiber; all-fibers; inclusion; module Plane)

  Package : Type ℓ
  Package = Σ[ p ∈ Product ] Σ[ a ∈ Associative ] Σ[ f ∈ (S₊∙ 15 →∙ S₊∙ 8) ]
    (f ≡ Build.projection p a)
    × ((fiber (f .fst) S.north , (ptSn 15 , f .snd)) ≃∙ S₊∙ 7)

  build : (p : Product) → Associative → Package
  build p a = p , a , Build.projection p a , refl , Build.base-fiber p a
  from-comparison : Product → Package
  from-comparison p = build p (associator p)
  from-mere-associativity : (p : Product) → PT.∥ Associative ∥₁ → PT.∥ Package ∥₁
  from-mere-associativity p = PT.map (build p)
  from-null : Null → Package
  from-null n = from-comparison (Source.product-from-null n)

  module FromNull (n : Null) where
    product : Product
    product = Source.product-from-null n
    associate : Associative
    associate = associator product
    module Geometry = Build product associate
      using (octonion-product; octonion-left-unit; octonion-right-unit;
        Family; total; projection; base-fiber; all-fibers; inclusion; module Plane)
    open Geometry public
    package : Package
    package = build product associate
