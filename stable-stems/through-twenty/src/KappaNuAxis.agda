{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module KappaNuAxis where

-- The h₂h₄ lifts in degree 18 remove the two early kernels in
-- degree 17. This allows d₀h₂ to survive on the sphere and keeps
-- its image separate from the h₁²h₄ product three layers up.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π')
open import Cubical.Algebra.Group.Morphisms using (isInKer; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; isInjective→isMono)
open import StableTower
open import StableProfiles
open import HopfWitnesses using (ν₆₀; nu60; η₆₂; eta62)
import StableTimeline
import StableHopfReadings
import SphericalBoundary
import RestrictRow
import NuStarAxis
import NuStarDoubles
import BinaryCoordinate
import AdamsDoubleReadout as Read
open ST using (∣_∣₂)

module Over (t : T₁₂) where
  open StableTimeline.Over t using
    (t₅; module B₀; module D₀; module B₁; module D₁; X₂; o₂; module B₂; X₃; o₃; module B₃;
     module D₃; X₄; o₄; module B₄; X₅; o₅; module C₅; module R₅′; h₂)
  f₁ = B₀.proj 62
  f₂ = compGroupHom (B₁.proj 62) f₁
  f₃ = compGroupHom (B₂.proj 62) f₂
  f₄ = compGroupHom (B₃.proj 62) f₃
  f₅ = compGroupHom (B₄.proj 62) f₄

  private
    module A = StableHopfReadings.Over.KappaNu t ν₆₀ using (lifts; module A)
    module B = StableHopfReadings.Over.StarEta t η₆₂ using (lifts; module A)
    module N = BinaryCoordinate.Positive 61 P3 42 X₃ o₃ (o₃ (7 , tt)) (D₃.null (7 , tt)) using (next; r)
    module R = C₅.Axis (6 , tt) using (r)

    abstract
      mono : isInjective f₃
      mono x e = NuStarAxis.Over.mono t x (D₁.vacant 62 tt _ (D₀.vacant 62 tt _ e))

  abstract
    mono₄ : isInjective f₄
    mono₄ x e = NuStarDoubles.Over.mono t _ (mono _ e)

    invisible : (x : π' 63 X₅) → isInKer f₅ x → isInKer R.r x
    invisible x e = lemma x (mono₄ _ e)
      where
      lemma : (y : π' 63 X₅) → isInKer (B₄.proj 62) y → isInKer R.r y
      lemma = SphericalBoundary.At.on-kernel 62 B₄.S.q ∣ o₅ (6 , tt) ∣₂ (R₅′.boundary (6 , tt))
        (R₅′.incidence (snd t₅) (6 , tt))
        (RestrictRow.AtLayer.on-sphere P4 40 22 (R5 6) tt)

    survives : (u : S₊∙ 60 →∙ X₄) → A.A.Reads u ∣ o₄ (3 , tt) ∣₂ →
      ¬ isInKer f₄ ∣ u ∘∙ ν₆₀ ∣₂
    survives u hit h = T.rec Empty.isProp⊥ (λ { (v , nz , e) →
      nz (invisible ∣ v ∣₂ (cong (λ z → fst f₄ ∣ z ∣₂) e ∙ h)) }) (A.lifts nu60 u hit)

    outside : (v : S₊∙ 62 →∙ X₂) → B.A.Reads v ∣ o₂ (8 , tt) ∣₂ →
      (x : π' 63 X₄) → ¬ (fst f₂ ∣ v ∘∙ η₆₂ ∣₂ ≡ fst f₄ x)
    outside v hit x h = T.rec Empty.isProp⊥ (λ { (w , nz , e) →
      nz (cong (fst N.r) (isInjective→isMono f₃ mono {x = ∣ w ∣₂} {y = fst (B₃.proj 62) x}
        (cong (λ z → fst f₂ ∣ z ∣₂) e ∙ h)) ∙ N.next x) }) (B.lifts eta62 v hit)
