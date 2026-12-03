{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.NaturalSmashTotalChart where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Properties using (post∘∙equiv)
open import Cubical.Foundations.Isomorphism
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
import HopfInvariantOne.Geometry.SmashStaircase as Grid
import HopfInvariantOne.Geometry.SmashInnerTensorSource as Left
import HopfInvariantOne.Geometry.NaturalIteratedConePost as Post
import HopfInvariantOne.Geometry.PointedYoneda as Yoneda

module At {ℓ : Level} {A B C D : Pointed ℓ} (f : A →∙ B) (g : C →∙ D) where
  private
    module N = Post.At (idfun∙ A ⋀→∙ g) (f ⋀→∙ idfun∙ C) (f ⋀→∙ idfun∙ D)
      (idfun∙ B ⋀→∙ g) (Grid.smash-square f g)
    module L = Left.At f g using (e₂; e₃)
  module S = N.S
  module R = N.R
  Q = S.S.Q
  T = cofib∙ (f .fst) ⋀∙ cofib∙ (g .fst)
  -- Only the independent single-factor equivalences are used here.
  single-factors : R.Itr ≃∙ T
  single-factors = compEquiv∙ L.e₂ L.e₃
  module For (Z : Pointed ℓ) where
    fields : Iso (T →∙ Z) (S.For.Data Z)
    fields = compIso (invIso (post∘∙equiv single-factors)) (invIso (R.For.mapping Z))
    mapping : Iso (T →∙ Z) (Q →∙ Z)
    mapping = compIso fields (S.For.mapping Z)
  module Naturality {Z W : Pointed ℓ} (h : Z →∙ W) (a : T →∙ Z) where
    private
      x = a ∘∙ ≃∙map single-factors
      d = Iso.fun (For.fields Z) a
      before = R.For.mapping Z
      after = R.For.mapping W
    full-fields : S.Post.fields h d ≡ Iso.fun (For.fields W) (h ∘∙ a)
    full-fields = sym (Iso.ret after _) ∙ cong (Iso.inv after) (sym (N.natural h d)
      ∙ cong (h ∘∙_) (Iso.sec before x) ∙ sym (∘∙-assoc h a (≃∙map single-factors)))
    post : h ∘∙ Iso.fun (For.mapping Z) a ≡ Iso.fun (For.mapping W) (h ∘∙ a)
    post = S.Post.extend h d ∙ cong (Iso.fun (S.For.mapping W)) full-fields
  module Chart = Yoneda.Construction Q T For.mapping (λ h a → sym (Naturality.post h a))
  open Chart public using (forward; backward; represents; backward-forward; forward-backward; equivalence)
