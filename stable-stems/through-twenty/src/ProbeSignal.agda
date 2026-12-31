{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProbeSignal where

-- A class on the comparison fibre is harmless if it has a representative
-- in the kernel of the base character. This avoids choosing a character
-- on the full cohomology group of the fibre.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Data.Bool using (false)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomHom∙; 0ₕ∙; _+ₕ∙_)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural; SqRed⁺Hom)
open import AdamsTerms using (H; module At)
open import ProbeCharacter using (χ; module B)
open import ProbeCharacterConditions using (Drops)

open IsGroupHom
module Along {V X : Pointed₀} (π : V →∙ X) (test : χ X) where
  Zero : fst (H V 59) → Type
  Zero x = T.∥ Σ[ t ∈ fst (H X 59) ] (fst test t ≡ false) × (coHomFun∙ 59 π t ≡ x) ∥₁

  private
    module G = AbGroupStr (snd (H V 59))
    module A = AbGroupStr (snd (H X 59))

  abstract
    plus : (x y : fst (H V 59)) → Zero x → Zero y → Zero (x G.+ y)
    plus x y = T.map2 λ { (t , p , q) (u , r , s) → t A.+ u ,
      pres· (snd test) t u ∙ cong₂ B._+_ p r ,
      pres· (snd (coHomHom∙ {G = ℤ/2} 59 π)) t u ∙ cong₂ G._+_ q s }

    reflect : ((t : fst (H X 59)) → coHomFun∙ 59 π t ≡ 0ₕ∙ 59 → fst test t ≡ false) →
      (t : fst (H X 59)) → Zero (coHomFun∙ 59 π t) → fst test t ≡ false
    reflect kernel t = T.rec (B.is-set _ _) λ { (u , e , p) → sym (B.+IdR _)
      ∙ cong (fst test t B.+_) (sym e) ∙ sym (pres· (snd test) t u)
      ∙ kernel (t A.+ u) (pres· (snd (coHomHom∙ {G = ℤ/2} 59 π)) t u
        ∙ cong (coHomFun∙ 59 π t G.+_) p ∙ At.red-two V 59 _) }

    additive : (x y : fst (H V 53)) → Zero (SqRed⁺ 54 5 (SqRed⁺ 53 1 x)) →
      Zero (SqRed⁺ 54 5 (SqRed⁺ 53 1 y)) → Zero (SqRed⁺ 54 5 (SqRed⁺ 53 1 (x +ₕ∙ y)))
    additive x y h e = subst Zero (sym (cong (SqRed⁺ 54 5) (pres· (snd (SqRed⁺Hom {A = V} 53 1)) x y)
      ∙ pres· (snd (SqRed⁺Hom {A = V} 54 5)) (SqRed⁺ 53 1 x) (SqRed⁺ 53 1 y)))
      (plus _ _ h e)

  module AtBase (property : Drops X test) where
    private module L = Drops {X} {test} property using (fifth; fourth; seventh)

    abstract
      fifth : (z : fst (H X 53)) → Zero (SqRed⁺ 54 5 (SqRed⁺ 53 1 (coHomFun∙ 53 π z)))
      fifth z = T.∣ SqRed⁺ 54 5 (SqRed⁺ 53 1 z) , L.fifth z ,
        SqRed⁺-natural 54 5 π (SqRed⁺ 53 1 z) ∙ cong (SqRed⁺ 54 5) (SqRed⁺-natural 53 1 π z) ∣₁

      fourth : (z : fst (H X 52)) → Zero (SqRed⁺ 55 4 (SqRed⁺ 53 2 (SqRed⁺ 52 1 (coHomFun∙ 52 π z))))
      fourth z = T.∣ SqRed⁺ 55 4 (SqRed⁺ 53 2 (SqRed⁺ 52 1 z)) , L.fourth z ,
        SqRed⁺-natural 55 4 π (SqRed⁺ 53 2 (SqRed⁺ 52 1 z))
        ∙ cong (SqRed⁺ 55 4) (SqRed⁺-natural 53 2 π (SqRed⁺ 52 1 z)
          ∙ cong (SqRed⁺ 53 2) (SqRed⁺-natural 52 1 π z)) ∣₁

      seventh : (z : fst (H X 52)) → Zero (SqRed⁺ 52 7 (coHomFun∙ 52 π z))
      seventh z = T.∣ SqRed⁺ 52 7 z , L.seventh z , SqRed⁺-natural 52 7 π z ∣₁
