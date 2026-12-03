{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.OddSmashSquare where

-- The literal self-smash of any map from a positive odd sphere to a
-- positive even sphere is killed by 2 in its actual homotopy group.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.S1.Base using (base; loop)
open import Cubical.HITs.Susp.Base using (north; south; merid)
open import Cubical.HITs.SmashProduct.Base using (_⋀→∙_)
open import Cubical.HITs.SmashProduct.SymmetricMonoidal using (⋀comm-sq)
open import Cubical.Homotopy.Group.Base using (π'Gr; -Π)
open import Cubical.Algebra.Group.Base
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.SphereSmashTwist as Sign

pre-reflection : ∀ {ℓ} {Z : Pointed ℓ} (k : ℕ) (f : S₊∙ (suc k) →∙ Z)
  → f ∘∙ Sign.negative k ≡ -Π f
pre-reflection zero f = ΣPathP ((funExt λ { base → refl ; (loop i) → refl }) , sym (lUnit (f .snd)))
pre-reflection (suc k) f = ΣPathP
  ((funExt λ { north → refl ; south → refl ; (merid x i) → refl }) , sym (lUnit (f .snd)))

module Construction (n m : ℕ) (α : S₊∙ (suc n) →∙ S₊∙ (suc m))
  (a b : ℕ) (odd : suc n ≡ suc (a + a)) (even : suc m ≡ b + b) where
  module D = Sign.At n
  module T = Sign.At m
  smash = α ⋀→∙ α
  back = ≃∙map (invEquiv∙ D.orientation)
  f : D.S →∙ T.S
  f = (T.orient ∘∙ smash) ∘∙ back

  private
    f-square : f ∘∙ D.orient ≡ T.orient ∘∙ smash
    f-square = ∘∙-assoc (T.orient ∘∙ smash) back D.orient
      ∙ cong ((T.orient ∘∙ smash) ∘∙_) (≃∙→ret/sec∙ D.orientation .fst) ∙ ∘∙-idˡ _

    commute : (T.orient ∘∙ smash) ∘∙ D.twist ≡ (T.orient ∘∙ T.twist) ∘∙ smash
    commute = ∘∙-assoc T.orient smash D.twist ∙ cong (T.orient ∘∙_) (sym (⋀comm-sq α α))
      ∙ sym (∘∙-assoc T.orient T.twist smash)

    precompose : ST.∣ (f ∘∙ Sign.negative D.k) ∘∙ D.orient ∣₂ ≡ ST.∣ f ∘∙ D.orient ∣₂
    precompose = cong ST.∣_∣₂ (∘∙-assoc f (Sign.negative D.k) D.orient)
      ∙ cong (ST.map (f ∘∙_)) (sym (D.odd-twist a odd))
      ∙ cong ST.∣_∣₂ (sym (∘∙-assoc f D.orient D.twist) ∙ cong (_∘∙ D.twist) f-square ∙ commute)
      ∙ cong (ST.map (_∘∙ smash)) (T.even-twist b even)
      ∙ cong ST.∣_∣₂ (sym f-square)

    cancel : (v : D.S →∙ T.S) → (v ∘∙ D.orient) ∘∙ back ≡ v
    cancel v = ∘∙-assoc v D.orient back ∙ cong (v ∘∙_) (≃∙→ret/sec∙ D.orientation .snd) ∙ ∘∙-idˡ v

  module G = GroupStr (π'Gr D.k T.S .snd)
  square-class : π'Gr D.k T.S .fst
  square-class = ST.∣ f ∣₂

  own-inverse : G.inv square-class ≡ square-class
  own-inverse = cong ST.∣_∣₂ (sym (pre-reflection D.k f) ∙ sym (cancel (f ∘∙ Sign.negative D.k)))
    ∙ cong (ST.map (_∘∙ back)) precompose ∙ cong ST.∣_∣₂ (cancel f)

  killed-by-two : G._·_ square-class square-class ≡ G.1g
  killed-by-two = cong (G._·_ square-class) (sym own-inverse) ∙ G.·InvR square-class
