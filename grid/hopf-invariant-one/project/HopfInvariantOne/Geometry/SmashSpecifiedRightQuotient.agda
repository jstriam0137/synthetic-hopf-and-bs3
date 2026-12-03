{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashSpecifiedRightQuotient where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws using (cong-∙; lUnit; rUnit)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Pushout.Base using (inr)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_; ⋀comm→∙; ⋀comm→²)
open import Cubical.HITs.SmashProduct.SymmetricMonoidal using (⋀comm-sq)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.CofiberCounitNaturality as Cone
import HopfInvariantOne.Geometry.SmashTotalConePartialNulls as Partial
import HopfInvariantOne.Geometry.SmashTotalConeZeroTracks as Zero
import HopfInvariantOne.Geometry.SmashSpecifiedSingleQuotient as Single
import HopfInvariantOne.Geometry.NaturalSmashCofiber as Natural
import HopfInvariantOne.Geometry.SmashCofiberMappingNaturality as Mapping
import HopfInvariantOne.Geometry.SmashMappingPureNaturality as Pure
import HopfInvariantOne.Geometry.PointedCofiberArrowNaturality as Arrow

module At {ℓ : Level} (X : Pointed ℓ) {A B : Pointed ℓ} (f : A →∙ B) where
  module L = Partial.Left f X
  module R = Partial.Right X f
  private
    module W = Natural.Right X f using (forward; equivalence)
    module S = Single.At f X using (specific; agrees)
    module N₁ = Zero.Target X R.G.Cofiber
    module N₂ = Zero.Target R.G.Cofiber X
    T = R.G.Cofiber ⋀∙ X
    s : X ⋀∙ R.G.Cofiber →∙ T
    s = ⋀comm→∙
    t : T →∙ X ⋀∙ R.G.Cofiber
    t = ⋀comm→∙
    module E = Arrow.Construction R.v L.u ⋀comm→∙ ⋀comm→∙ (⋀comm-sq (idfun∙ X) f)
    c : Cone.PointedCone L.u T
    c = L.d , L.null
    w : Cone.PointedCone R.v (X ⋀∙ R.G.Cofiber)
    w = R.d , R.null
    c₀ = E.precompose T c
    w₀ = Cone.pointed-cone-postcompose R.v s w
    p₁ = E.codomain T c
    p₂ = sym (⋀comm-sq (idfun∙ X) R.G.quotient)
    p₃ = sym (Cone.postcompose-cone-codomain R.v s w)
    p = p₁ ∙ p₂ ∙ p₃
    ambient-at : (x : typ X) (b : typ B) → cong (λ h → h .fst (inr (x , b))) p ≡ refl
    ambient-at x b = cong-∙ ev p₁ (p₂ ∙ p₃) ∙ Pure.zero-loop (E.codomain-at T c (inr (x , b)))
      (cong-∙ ev p₂ p₃ ∙ Pure.zero-loop refl (cong sym (Mapping.postcompose-cone-codomain-at R.v s w (inr (x , b)))))
      where ev = λ h → h .fst (inr (x , b))
    module Element (x : typ X) (a : typ A) where
      ev = λ (h : X ⋀∙ A →∙ T) → h .fst (inr (x , a))
      η = cong (λ h → h .fst a) R.G.quotient-null
      from-left : cong ev (c₀ .snd) ≡ N₂.left x η
      from-left = E.null-at T c (inr (x , a)) ∙ sym (lUnit _) ∙ L.pure a x
      from-right : cong ev (w₀ .snd) ≡ N₂.left x η
      from-right = Mapping.postcompose-cone-null-at R.v s w (inr (x , a)) ∙ sym (rUnit _)
        ∙ cong (cong (s .fst)) (R.pure x a)
        ∙ cong-∙ (s .fst) (cong (N₁.pair x) η) (sym (N₁.lx x))
      fills = from-left ∙ sym from-right ∙ lUnit _ ∙ cong (_∙ cong ev (w₀ .snd)) (sym (ambient-at x (f .fst a)))
    coordinates : c₀ ≡ w₀
    coordinates = ΣPathP (p , Mapping.smash-null-square-from-core (cong (_∘∙ R.v) p) (c₀ .snd) (w₀ .snd) Element.fills)
    involution : t ∘∙ s ≡ idfun∙ _
    involution = ΣPathP (funExt ⋀comm→² , sym (rUnit refl))
  specific = Cof.PointedArrow.specified-extension R.v R.d R.null
  swap-square : S.specific ∘∙ E.map ≡ s ∘∙ specific
  swap-square = E.extension-precompose T c ∙ cong (Iso.fun (Cone.pointedConeMappingIso R.v T)) coordinates
    ∙ sym (Cone.pointed-cone-extension-natural R.v s w)
  agrees : W.forward ≡ specific
  agrees = cong (λ j → t ∘∙ (j ∘∙ E.map)) S.agrees ∙ cong (t ∘∙_) swap-square
    ∙ sym (∘∙-assoc t s specific) ∙ cong (_∘∙ specific) involution ∙ ∘∙-idʳ specific
  equivalence : isEquiv (specific .fst)
  equivalence = subst isEquiv (cong fst agrees) (W.equivalence .fst .snd)
