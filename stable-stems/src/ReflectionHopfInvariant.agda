{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module ReflectionHopfInvariant where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (symDistr)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Data.Nat using (isSetℕ)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Susp.Base using (north; south; merid)
open import Cubical.HITs.Pushout using (inl; inr; push)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as T
open import Cubical.ZCohomology.Base using (coHom; coHomK)
open import Cubical.ZCohomology.GroupStructure using (coHomFun; -ₕ_; -ₖ_)
open import Cubical.ZCohomology.Groups.Sn using (Hⁿ-Sⁿ≅ℤ)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_)
open import Cubical.ZCohomology.RingStructure.RingLaws using (-ₕDistₗᵣ)
open import Cubical.Homotopy.HopfInvariant.Base
  using (HopfInvariantPush; Hopfα; Hopfα-Iso; Hopfβ-Iso; SphereHopfCohomIso; HIPSphereCohomIso; HopfInvariant)
open import GridSphereReflection using (reflection)

module Compare (f : S₊∙ 7 →∙ S₊∙ 4) where
  g = reflection ∘∙ f
  private
    Cone = HopfInvariantPush 2
    cone : Cone (fst f) → Cone (fst g)
    cone (inl x) = inl x
    cone (inr y) = inr (fst reflection y)
    cone (push a i) = push a i

    -- On the bottom sphere, pullback along reflection negates its cocycle.
    negative : (x : S₊ 4) → Path (coHomK 4) T.∣ fst reflection x ∣ₕ (-ₖ_ {n = 4} T.∣ x ∣ₕ)
    negative north = refl
    negative south = refl
    negative (merid a i) j = T.∣ symDistr (merid a) (sym (merid north)) j i ∣ₕ

    bottom : coHomFun 4 cone (Hopfα 2 g) ≡ -ₕ Hopfα 2 f
    bottom = sym (Iso.ret low _) ∙ cong (Iso.inv low) middle ∙ Iso.ret low _
      where
      low = HIPSphereCohomIso 2 f
      middle : Iso.fun low (coHomFun 4 cone (Hopfα 2 g)) ≡ Iso.fun low (-ₕ Hopfα 2 f)
      middle = cong ST.∣_∣₂ (funExt negative)

    -- The comparison fixes the attaching S⁷, including its orientation.
    top-f = fst (SphereHopfCohomIso 2 f)
    top-g = fst (SphereHopfCohomIso 2 g)

    top-naturality : (z : coHom 7 (S₊ 7)) →
      coHomFun 8 cone (fst top-g z) ≡ fst top-f z
    top-naturality = ST.elim (λ _ → ST.isSetPathImplicit)
      (λ v → cong ST.∣_∣₂ (funExt λ { (inl _) → refl ; (inr _) → refl ; (push a i) → refl }))

    coordinates : (y : coHom 8 (Cone (fst g))) →
      Iso.fun (fst (Hopfβ-Iso 2 f)) (coHomFun 8 cone y) ≡ Iso.fun (fst (Hopfβ-Iso 2 g)) y
    coordinates y = cong (Iso.fun (fst (Hⁿ-Sⁿ≅ℤ 6)))
      (cong (invEq top-f) (cong (coHomFun 8 cone) (sym (secEq top-g y))
          ∙ top-naturality (invEq top-g y)) ∙ retEq top-f _)

    square-coordinate : (u : S₊∙ 7 →∙ S₊∙ 4) → HopfInvariant 2 u ≡
      Iso.fun (fst (Hopfβ-Iso 2 u)) (Hopfα 2 u ⌣ Hopfα 2 u)
    square-coordinate u = cong (Iso.fun (fst (Hopfβ-Iso 2 u)))
      (cong (λ p → subst (λ k → coHom k (Cone (fst u))) p (Hopfα 2 u ⌣ Hopfα 2 u))
        (isSetℕ 8 8 _ refl) ∙ transportRefl _)

  reflection-preserves-invariant : HopfInvariant 2 g ≡ HopfInvariant 2 f
  reflection-preserves-invariant = square-coordinate g ∙ sym (coordinates (Hopfα 2 g ⌣ Hopfα 2 g))
    ∙ cong (Iso.fun (fst (Hopfβ-Iso 2 f))) (cong₂ _⌣_ bottom bottom ∙ -ₕDistₗᵣ 4 4 (Hopfα 2 f) (Hopfα 2 f))
    ∙ sym (square-coordinate f)
