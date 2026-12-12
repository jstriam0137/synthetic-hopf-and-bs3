{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module RelativeMixedDegree where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit)
open import Cubical.HITs.Sn using (S₊∙; S₊)
open import Cubical.HITs.Susp using (north; south; merid)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base
open import Cubical.Data.Int.Base using (ℤ; pos; _·_)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.Groups.Sn using (Hⁿ-Sⁿ≅ℤ)
import HalfSmashAxisHomotopy as Half
import RelativeBottomCollapse as B
import RelativeMixedCup as M
import JamesRimPrimaryLift as J
import ThirdMixedCupBoundary as T

private
  module P = Half.Axes M.K M.K 4
  mul : (M.K ×∙ M.K) →∙ M.K
  mul = (λ p → fst p ∙ snd p) , sym (rUnit refl)
  ∙Π-loop : (f g : S₊∙ 5 →∙ M.K) → mul ∘∙ P.pair f g ≡ ∙Π f g
  ∙Π-loop f g = cong (mul ∘∙_) (sym (P.pair-splits f g))
    ∙ ∙Π∘∙ 4 (P.pair f 1Π) (P.pair 1Π g) mul
    ∙ cong₂ ∙Π (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ x → sym (rUnit (fst f x))))
                (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ x → sym (lUnit (fst g x))))

  class : π' 5 M.K → coHom 6 (S₊ 6)
  class = ST.map (λ x → T.deloop (fst x))
  plus : (f g : S₊∙ 5 →∙ M.K) →
    class (·π' 4 ST.∣ f ∣₂ ST.∣ g ∣₂) ≡ class ST.∣ f ∣₂ +ₕ class ST.∣ g ∣₂
  plus f g = cong class (cong ST.∣_∣₂ (sym (∙Π-loop f g))) ∙ cong ST.∣_∣₂ (funExt λ
    { north → refl ; south → refl ; (merid x i) j → ∙≡+₂ 4 (fst f x) (fst g x) j i })
  from-loops : GroupHom (π'Gr 4 M.K) (coHomGr 6 (S₊ 6))
  fst from-loops = class
  snd from-loops = makeIsGroupHom (ST.elim2 (λ _ _ → ST.isSetPathImplicit) plus)

H⁶-degree = GroupIso→GroupHom (Hⁿ-Sⁿ≅ℤ 5)
pairing : (B.C →∙ M.K) → GroupHom (π'Gr 4 B.C) ℤGroup
pairing λ₅ = compGroupHom (π'∘∙Hom 4 λ₅) (compGroupHom from-loops H⁶-degree)

-- For a concrete lift of the attaching sphere, the pairing is literally
-- the degree of the delooped restriction to its quotient image.
evaluates : (λ₅ : B.C →∙ M.K) (f : S₊∙ 5 →∙ J.Q.fib) →
  fst (pairing λ₅) (fst (B.L.A→B 4) ST.∣ f ∣₂) ≡
    fst H⁶-degree ST.∣ T.deloop (λ x → fst λ₅ (fst B.quote-bottom (fst f x))) ∣₂
evaluates λ₅ f = refl
