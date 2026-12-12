{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.ProjectiveLast where

-- Any map on CP⁴ which is null on CP³ descends along the collapse
-- to the eight-sphere. Its next obstruction is killed by two, using
-- only the exponent of π₉(S⁸), independent of π₉(S³).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡; isHomogeneousPath)
open import Cubical.Foundations.GroupoidLaws using (rCancel)
open import Cubical.Data.Int using (pos)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap using (botᵣ; hom-botᵣ)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.ProjectiveExtension using (module CP; module Sphere; L; obs; attach)
open import StemSeven.ProjectiveCollapse using (module Factor)
import StemSeven.NineEight as N

G = π'Gr 9 (S₊∙ 3)

private
  adj : GroupHom (π'Gr 8 (Ω (S₊∙ 3))) G
  fst adj = ST.map (botᵣ {A = S₊∙ 2} 9)
  snd adj = makeIsGroupHom (ST.elim2 (λ _ _ → ST.isSetPathImplicit)
    (λ f g → cong ST.∣_∣₂ (hom-botᵣ {A = S₊∙ 2} 8 f g)))

  module Post (t : S₊ 9 → S₊ 8) (r : S₊ 8 → L) where
    b = t (ptSn 9)
    B : Pointed₀
    B = S₊ 8 , b
    t₀ : S₊∙ 9 →∙ B
    t₀ = t , refl
    r₀ : B →∙ Ω (S₊∙ 3)
    r₀ = (λ x → r x ∙ sym (r b)) , rCancel (r b)
    read = compGroupHom (π'∘∙Hom 8 r₀) adj
    compare : Sphere.value 8 (r ∘ t) ≡ fst read ST.∣ t₀ ∣₂
    compare = cong (fst adj) (cong ST.∣_∣₂
      (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))

    abstract
      two : pos 2 ℤ[ G ]· Sphere.value 8 (r ∘ t) ≡ 1π' 10
      two = cong (pos 2 ℤ[ G ]·_) compare ∙ sym (homPresℤ· read ST.∣ t₀ ∣₂ (pos 2))
        ∙ cong (fst read) (N.any b ST.∣ t₀ ∣₂) ∙ IsGroupHom.pres1 (snd read)

abstract
  twice : (f : CP.HP 4 → L) →
    ((z : CP.HP 3) → f (CP.inclusion 3 z) ≡ refl) →
    pos 2 ℤ[ G ]· obs 4 f ≡ 1π' 10
  twice f h = cong (λ v → pos 2 ℤ[ G ]· obs 4 v) (funExt F.triangle)
    ∙ Post.two (F.collapse ∘ attach 4) F.factor
    where
    module F = Factor 3 f h
