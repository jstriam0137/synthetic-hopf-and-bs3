{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NormalizedFourthSquare where

-- A unique relative class on the universal domain. Exactness gives
-- all solutions up to a primary operation. The projective constraint
-- kills the sole surviving coefficient of that operation.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation using (∣_∣₂; squash₂)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using
  (coHomRed; coHomRedGr; coHomFun∙; coHomHom∙; 0ₕ∙; _+ₕ∙_)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import FourthSquareRelation as Relation
import ProjectiveEighthPower as Eighth
open import AdemSquareDomain hiding (module With)
open import AdemReference using (U; Y₀; R; Expansion; universal; Operation)
import AdemReference as Ref
open import AdamsTerms using (module At)
open IsGroupHom

module D = LES.Sequence p ℤ/2 67
module G = AbGroupStr (snd (coHomRedGr 67 ℤ/2 A))

Ξ : coHomRed 68 ℤ/2 L.Cofiber
Ξ = Relation.row h₂ h₄ h₅

Class : Type
Class = coHomRed 67 ℤ/2 A

Boundary : Class → Type
Boundary z = fst D.connecting z ≡ Ξ

Normalized : Class → Type
Normalized z = Boundary z × (coHomFun∙ 67 reference z ≡ 0ₕ∙ 67)

Selected : Type
Selected = Σ[ z ∈ Class ] Normalized z

private
  module H = Exact.Functor ℤ/2 67 using (compose)
  module J = Exact.Functor ℤ/2 68
  module I = AbGroupStr (snd (coHomRedGr 67 ℤ/2 Y₀))

  abstract
    kernel : coHomFun∙ 68 L.quotient Ξ ≡ 0ₕ∙ 68
    kernel = Relation.natural L.quotient h₂ h₄ h₅
      ∙ cong₂ (λ x y → Relation.row (coHomFun∙ 62 L.quotient h₂) x y)
          (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM 64) refl))
          (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM 65) refl))
      ∙ cong (λ x → Relation.row x (SqRed⁺ 60 4 ∣ idfun∙ U ∣₂)
                         (SqRed⁺ 61 4 (SqRed⁺ 60 1 ∣ idfun∙ U ∣₂)))
          (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM 62) refl))
      ∙ Relation.zero ∣ idfun∙ U ∣₂

    pull : (w : Operation) → coHomFun∙ 67 reference (coHomFun∙ 67 p w) ≡ coHomFun∙ 67 R w
    pull w = H.compose reference p w ∙ cong (λ f → coHomFun∙ 67 f w) reference-read

    detects : coHomFun∙ 67 R universal ≡ Eighth.top 59
    detects = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM 67) refl)

  coordinate = Eighth.coordinate 59

  abstract
    recover : (x y : coHomRed 67 ℤ/2 Y₀) → fst coordinate x ≡ fst coordinate y → x ≡ y
    recover x y e = sym (retEq coordinate x) ∙ cong (invEq coordinate) e ∙ retEq coordinate y

  module Start (z : Class) (bd : Boundary z) where
    private
      a = coHomFun∙ 67 reference z
      b = coHomFun∙ 67 p universal
    abstract
      adjust : (t : Bool) → fst coordinate a ≡ t → Selected
      adjust false e = z , bd , recover a (0ₕ∙ 67) (e ∙ sym (Eighth.reads-zero 59))
      adjust true e = (z +ₕ∙ b) ,
        (pres· (snd D.connecting) z b ∙ cong (fst D.connecting z +ₕ∙_)
          (D.connecting-restriction-zero universal) ∙ U₁.+IdR _ ∙ bd) ,
        (pres· (snd (coHomHom∙ 67 reference)) z b
          ∙ cong₂ _+ₕ∙_ (recover a (Eighth.top 59) (e ∙ sym (Eighth.reads 59))) (pull universal ∙ detects)
          ∙ At.red-two Y₀ 67 (Eighth.top 59))
        where module U₁ = AbGroupStr (snd (coHomRedGr 68 ℤ/2 L.Cofiber))

abstract
  exists : T.∥ Selected ∥₁
  exists = T.map (λ z → Start.adjust (fst z) (snd z) _ refl)
    (D.kernel-quotient-image-connecting Ξ kernel)

module With (expand : Expansion) where
  private module All = Ref.With expand using (normal)

  abstract
    rigid : (z : Class) → fst D.connecting z ≡ 0ₕ∙ 68 → coHomFun∙ 67 reference z ≡ 0ₕ∙ 67 → z ≡ 0ₕ∙ 67
    rigid z bd norm = T.rec (squash₂ _ _) (λ { (w , eq) → sym eq
      ∙ All.normal A p zero₂ zero₄ zero₅ w (sym (pull w) ∙ cong (coHomFun∙ 67 reference) eq ∙ norm) })
      (D.kernel-connecting-image-restriction z bd)

    unique : isProp Selected
    unique (z , a , b) (w , c , d) = Σ≡Prop
      (λ _ → isProp× (squash₂ _ _) (squash₂ _ _))
      (sym (G.+IdR z) ∙ cong (z +ₕ∙_) (sym (At.red-two A 67 w))
       ∙ G.+Assoc z w w ∙ cong (_+ₕ∙ w) zero ∙ G.+IdL w)
      where
      zero : z +ₕ∙ w ≡ 0ₕ∙ 67
      zero = rigid (z +ₕ∙ w)
        (pres· (snd D.connecting) z w ∙ cong₂ _+ₕ∙_ a c ∙ At.red-two L.Cofiber 68 Ξ)
        (pres· (snd (coHomHom∙ 67 reference)) z w ∙ cong₂ _+ₕ∙_ b d ∙ I.+IdL _)

    selected : Selected
    selected = T.rec unique (λ x → x) exists
