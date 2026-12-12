{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemSeven.JamesMixedDegree where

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
import StemSeven.JamesBottomCollapse as B
import StemSeven.JamesMixedCup as M
import StemSeven.JamesReading as J
import StemSeven.JamesMixedBoundary as T

open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Homotopy.Loopspace using (Ω)
private module Any (n : ℕ) where
  K = Ω (coHomK-ptd (suc (suc n)))
  unloop : (S₊ (suc n) → typ K) → S₊ (suc (suc n)) → coHomK (suc (suc n))
  unloop u north = 0ₖ (suc (suc n))
  unloop u south = 0ₖ (suc (suc n))
  unloop u (merid s i) = u s i
  module P = Half.Axes K K n
  mul : (K ×∙ K) →∙ K
  mul = (λ p → fst p ∙ snd p) , sym (rUnit refl)
  ∙Π-loop : (f g : S₊∙ (suc n) →∙ K) → mul ∘∙ P.pair f g ≡ ∙Π f g
  ∙Π-loop f g = cong (mul ∘∙_) (sym (P.pair-splits f g))
    ∙ ∙Π∘∙ n (P.pair f 1Π) (P.pair 1Π g) mul
    ∙ cong₂ ∙Π (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ x → sym (rUnit (fst f x))))
                (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ x → sym (lUnit (fst g x))))

  class : π' (suc n) K → coHom (suc (suc n)) (S₊ (suc (suc n)))
  class = ST.map (λ x → unloop (fst x))
  plus : (f g : S₊∙ (suc n) →∙ K) →
    class (·π' n ST.∣ f ∣₂ ST.∣ g ∣₂) ≡ class ST.∣ f ∣₂ +ₕ class ST.∣ g ∣₂
  plus f g = cong class (cong ST.∣_∣₂ (sym (∙Π-loop f g))) ∙ cong ST.∣_∣₂ (funExt λ
    { north → refl ; south → refl ; (merid x i) j → ∙≡+₂ n (fst f x) (fst g x) j i })
  from-loops : GroupHom (π'Gr n K) (coHomGr (suc (suc n)) (S₊ (suc (suc n))))
  fst from-loops = class
  snd from-loops = makeIsGroupHom (ST.elim2 (λ _ _ → ST.isSetPathImplicit) plus)

H¹²-degree = GroupIso→GroupHom (Hⁿ-Sⁿ≅ℤ 11)
pairing : (B.C →∙ M.K) → GroupHom (π'Gr 10 B.C) ℤGroup
pairing λ₁₁ = compGroupHom (π'∘∙Hom 10 λ₁₁) (compGroupHom (Any.from-loops 10) H¹²-degree)

-- For a concrete lift of the attaching sphere, the pairing is literally
-- the degree of the delooped restriction to its quotient image.
evaluates : (λ₁₁ : B.C →∙ M.K) (f : S₊∙ 11 →∙ J.Q.fib) →
  fst (pairing λ₁₁) (fst (B.L.A→B 10) ST.∣ f ∣₂) ≡
    fst H¹²-degree ST.∣ T.deloop (λ x → fst λ₁₁ (fst B.quote-bottom (fst f x))) ∣₂
evaluates λ₁₁ f = cong (fst H¹²-degree)
  (cong ST.∣_∣₂ (same (λ x → fst λ₁₁ (fst B.quote-bottom (fst f x)))))
  where
  same : (u : S₊ 11 → typ M.K) → Any.unloop 10 u ≡ T.deloop u
  same u = funExt λ { north → refl ; south → refl ; (merid a i) → refl }

abstract
  evaluate-map : (m : B.C →∙ M.K) (f : S₊∙ 11 →∙ B.C) →
    fst (pairing m) ST.∣ f ∣₂ ≡ fst H¹²-degree ST.∣ T.deloop (λ x → fst m (fst f x)) ∣₂
  evaluate-map m f = cong (fst H¹²-degree)
    (cong ST.∣_∣₂ (same (λ x → fst m (fst f x))))
    where
    same : (u : S₊ 11 → typ M.K) → Any.unloop 10 u ≡ T.deloop u
    same u = funExt λ { north → refl ; south → refl ; (merid a i) → refl }
