{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CayleyDicksonAttachment where

-- The attaching composite is the retained HopfStage projection on its
-- actual seven-sphere total.  A complete nullhomotopy is transported
-- through that exact total coordinate and detects the original product.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Sn.Properties using (sphereConnected)
import SyntheticGeometry.BS3.HopfAttachingCriterion as Criterion
import SyntheticGeometry.BS3.LoopMultiplication as Loops
import SyntheticGeometry.BS3.Selected.HopfStage as Stage

module Construction {ℓ : Level} (B : Pointed ℓ) (e : S₊∙ 3 ≃∙ Ω B) where
  module Source = Criterion.Construction (S₊∙ 3) B e
    Stage.sphere3-multiply Stage.sphere3-unit-left Stage.sphere3-unit-right
    (isConnectedSubtr 2 2 (sphereConnected 3))
    using (Product; Null; classifier; from-product; agrees-from-null; module FromNull;
      PlaneExtension; from-extension; extension-from-product)

  attaching : S₊ 7 → typ B
  attaching = Source.classifier ∘ Stage.quaternionic-hopf-map .fst

  Null : Type ℓ
  Null = (z : S₊ 7) → pt B ≡ attaching z
  Product : Type ℓ
  Product = Source.Product
  Agreement : Type₀
  Agreement = (a x : S₊ 3)
    → Stage.sphere3-multiply a x ≡ Loops.multiply B (S₊∙ 3) e a x

  total-null : Null → Source.Null
  total-null n z = n (Stage.quaternionic-hopf-total .fst .fst z)
    ∙ cong (Source.classifier ∘ fst) (retEq (Stage.quaternionic-hopf-total .fst) z)

  product-from-null : Null → Product
  product-from-null n = Source.FromNull.product (total-null n)
  null-from-product : Product → Null
  null-from-product p z = Source.from-product p
    (invEq (Stage.quaternionic-hopf-total .fst) z)

  agreement-from-null : Null → Agreement
  agreement-from-null n = Source.agrees-from-null (total-null n)
  null-from-agreement : Agreement → Null
  null-from-agreement h = null-from-product λ a x → cong (e .fst .fst) (h a x)
    ∙ Loops.preserves B (S₊∙ 3) e a x

  criterion : (Null → Agreement) × (Agreement → Null)
  criterion = agreement-from-null , null-from-agreement

  plane-extension-from-product : Product → Source.PlaneExtension
  plane-extension-from-product = Source.extension-from-product
  product-from-plane-extension : Source.PlaneExtension → Product
  product-from-plane-extension = Source.from-extension
