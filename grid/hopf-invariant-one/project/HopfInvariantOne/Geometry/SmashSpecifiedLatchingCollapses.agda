{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashSpecifiedLatchingCollapses where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (cong-∙; lUnit; rUnit)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Pushout.Base using (inr; cofib∙)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.PointedPushout as P
import HopfInvariantOne.Geometry.PointedPushoutNull as Null
import HopfInvariantOne.Geometry.SmashTotalConePartialCollapses as Original
import HopfInvariantOne.Geometry.SmashTotalConePartialNulls as Partial
import HopfInvariantOne.Geometry.SmashSpecifiedSingleQuotient as Single
import HopfInvariantOne.Geometry.SmashSpecifiedRightQuotient as Other
import HopfInvariantOne.Geometry.SmashPushoutProduct as Product

module At {ℓ : Level} {A B C D : Pointed ℓ} (f : A →∙ B) (g : C →∙ D) where
  module O = Original.At f g
  module S = Partial.At f g
  private
    module R = Product.Construction.Orders f g using (module First; second-collapse)
    module L = Other.At A g using (specific; agrees)
    module H = Single.At f C using (specific; agrees)
    l : O.Latching →∙ cofib∙ (S.a .fst)
    l = R.second-collapse , Cof.PointedArrow.quotient S.a .snd
    r : O.Latching →∙ cofib∙ (S.b .fst)
    r = R.First.collapse , refl
    onL : (x : _) → cong (λ w → w .fst x) (S.left-data .snd .snd) ≡ cong (λ w → w .fst x) S.L.null
    onL x = cong-∙ (λ w → w .fst x) S.L.null (sym (Null.constant-compose S.b)) ∙ sym (rUnit _)
    onR : (x : _) → cong (λ w → w .fst x) (S.right-data .snd .snd) ≡ cong (λ w → w .fst x) (sym S.R.null)
    onR x = cong-∙ (λ w → w .fst x) (Null.constant-compose S.a) (sym S.R.null) ∙ sym (lUnit _)
    left-base : (L.specific ∘∙ l) .snd ≡ S.left .snd
    left-base i = Cof.PointedArrow.specified-extension-codomain S.a S.L.d S.L.null i .snd
    left-raw : P.map-to-raw S.a S.b S.Z (L.specific ∘∙ l) ≡ P.forget-cocone S.a S.b S.Z S.left-data
    left-raw = ΣPathP (refl , ΣPathP (refl , ΣPathP (funExt (λ x → sym (onL x)) , left-base)))
    right-raw : P.map-to-raw S.a S.b S.W (H.specific ∘∙ r) ≡ P.forget-cocone S.a S.b S.W S.right-data
    right-raw = ΣPathP (refl , ΣPathP (refl , ΣPathP (funExt (λ x → sym (onR x)) , sym (rUnit refl))))
  left : O.left ≡ S.left
  left = cong (_∘∙ l) L.agrees ∙ sym (P.rawMappingIso S.a S.b S.Z .Iso.sec (L.specific ∘∙ l))
    ∙ cong (P.raw-to-map S.a S.b S.Z) left-raw
    where open import Cubical.Foundations.Isomorphism
  right : O.right ≡ S.right
  right = cong (_∘∙ r) H.agrees ∙ sym (P.rawMappingIso S.a S.b S.W .Iso.sec (H.specific ∘∙ r))
    ∙ cong (P.raw-to-map S.a S.b S.W) right-raw
    where open import Cubical.Foundations.Isomorphism
