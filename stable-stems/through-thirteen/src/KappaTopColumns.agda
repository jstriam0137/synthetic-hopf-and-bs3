{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module KappaTopColumns where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Unit using (tt)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodLayerRealization using (CohomologySquares)
open import LayerWords using (H; module Layer)

open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isSurjective; isInjective)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomHom∙)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.SteenrodLayerRealization using (pullback)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom; SqRed⁺-natural; module Connecting)
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
open import LayerWords using (module A)
open import OperationSpan using (K; u; tested; module Data; module Span)
open import KappaResolution
open IsGroupHom

-- The full degree-35 image of the five coordinates is already
-- determined by restriction to K(ℤ/2,18). The 40 word calculations
-- below use only the eight relations in internal degrees 2 to 11.
open import KappaPrimarySpan using (fund; primary)
import KappaTopSection
import KappaAxes
open E using (generator) renaming (sum to _⊕_; square to sq)
rows : (i : Fin 8) → E.Term (r i)
rows (0 , _) = S₂
rows (1 , _) = S₄
rows (2 , _) = S₅
rows (3 , _) = S₇
rows (4 , _) = S₈
rows (5 , _) = S₉
rows (6 , _) = S₁₀
rows (suc (suc (suc (suc (suc (suc (suc (_))))))) , _) = S₁₁

module At {Z : Pointed₀} (j : K 18 →∙ Z)
  (z : E.Generators (CohomologySquares Z))
  (reads : (i : Fin 5) → coHomFun∙ (e i) j (z i) ≡ primary i)
  (van : (i : Fin 8) → E.evaluate (CohomologySquares Z) z (rows i) ≡ 0ₕ∙ (r i)) where
  module S = KappaTopSection.Section z
  private
    V = λ (t : E.Term 35) → E.evaluate (CohomologySquares Z) z t
    W = λ (t : P.Term 35) → P.evaluate (CohomologySquares (K 18)) fund t
    h = fst S.hom
    plus = A._+_ Z 35
    Good : H 35 Z → Type₀
    Good x = h (coHomFun∙ 35 j x) ≡ x
    abstract
      after : (k i : ℕ) {x : H k Z} → x ≡ 0ₕ∙ k → SqRed⁺ k i x ≡ 0ₕ∙ _
      after k i p = cong (SqRed⁺ k i) p ∙ pres1 (snd (SqRed⁺Hom k i))
      zero : {x y : H 35 Z} → x ≡ 0ₕ∙ 35 → y ≡ 0ₕ∙ 35 → plus x y ≡ 0ₕ∙ 35
      zero p q = cong₂ plus p q ∙ A.+IdL Z 35 _
      first : (a : E.Term 35) (b : P.Term 35)
        → E.evaluate (CohomologySquares (K 18)) primary a ≡ W b
        → coHomFun∙ 35 j (V a) ≡ W b
      first a b p = E.map-evaluation (pullback j) z a
        ∙ E.generators-evaluation (CohomologySquares (K 18)) _ primary reads a ∙ p
      add : {a b : H 35 (K 18)} {x y : H 35 Z} → h a ≡ x → h b ≡ y →
        h (A._+_ (K 18) 35 a b) ≡ plus x y
      add p q = pres· (snd S.hom) _ _ ∙ cong₂ plus p q
      step : (a : E.Term 35) (b : P.Term 35) (c t : E.Term 35)
        → coHomFun∙ 35 j (V a) ≡ W b → h (W b) ≡ V c
        → E.Good (E.sum (E.sum c t) a) → V t ≡ 0ₕ∙ 35 → Good (V a)
      step a b c t p q m l = cong h p ∙ q ∙ sym (A.+IdR Z 35 _)
        ∙ cong (plus (V c)) (sym l) ∙ E.At.equal Z (E.sum c t) a m z
      prop : (x : H 35 Z) → isProp (Good x)
      prop _ = ST.squash₂ _ _
      base : Good (0ₕ∙ 35)
      base = cong h (pres1 (snd (coHomHom∙ 35 j))) ∙ pres1 (snd S.hom)
      closed : {x y : H 35 Z} → Good x → Good y → Good (plus x y)
      closed p q = cong h (pres· (snd (coHomHom∙ 35 j)) _ _) ∙ add p q

      axis1′9-4-2-1 : Good (V (sq 9 (sq 4 (sq 2 (sq 1 (generator (0 , tt)))))))
      axis1′9-4-2-1 = step (sq 9 (sq 4 (sq 2 (sq 1 (generator (0 , tt)))))) P.zero-term
        E.zero-term (sq 9 (sq 4 (sq 2 S₂)))
        (first (sq 9 (sq 4 (sq 2 (sq 1 (generator (0 , tt)))))) P.zero-term (P.At.equal (K 18) (P.square 9 (P.square 4 (P.square 2 (P.square 1 e₁)))) P.zero-term (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
        (pres1 (snd S.hom)) (λ { (0 , _) → refl ; (1 , _) → refl ; (2 , _) → refl ; (3 , _) → refl ; (4 , _) → refl ; (suc (suc (suc (suc (suc (_))))) , ()) })
        (after 26 9 (after 22 4 (after 20 2 (van (0 , tt)))))
      axis1′10-4-2 : Good (V (sq 10 (sq 4 (sq 2 (generator (0 , tt))))))
      axis1′10-4-2 = step (sq 10 (sq 4 (sq 2 (generator (0 , tt))))) (P.square 10 (P.square 4 (P.square 2 (P.square 1 (P.generator (0 , tt))))))
        (KappaTopSection.choose (10 ∷ 4 ∷ 2 ∷ 1 ∷ [])) E.zero-term
        (first (sq 10 (sq 4 (sq 2 (generator (0 , tt))))) (P.square 10 (P.square 4 (P.square 2 (P.square 1 (P.generator (0 , tt)))))) (P.At.equal (K 18) (P.square 10 (P.square 4 (P.square 2 e₁))) (P.square 10 (P.square 4 (P.square 2 (P.square 1 (P.generator (0 , tt)))))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
        S.on10-4-2-1 (λ { (0 , _) → refl ; (1 , _) → refl ; (2 , _) → refl ; (3 , _) → refl ; (4 , _) → refl ; (suc (suc (suc (suc (suc (_))))) , ()) })
        refl
      axis1′10-5-1 : Good (V (sq 10 (sq 5 (sq 1 (generator (0 , tt))))))
      axis1′10-5-1 = step (sq 10 (sq 5 (sq 1 (generator (0 , tt))))) P.zero-term
        E.zero-term (sq 10 (sq 5 S₂))
        (first (sq 10 (sq 5 (sq 1 (generator (0 , tt))))) P.zero-term (P.At.equal (K 18) (P.square 10 (P.square 5 (P.square 1 e₁))) P.zero-term (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
        (pres1 (snd S.hom)) (λ { (0 , _) → refl ; (1 , _) → refl ; (2 , _) → refl ; (3 , _) → refl ; (4 , _) → refl ; (suc (suc (suc (suc (suc (_))))) , ()) })
        (after 25 10 (after 20 5 (van (0 , tt))))
      axis1′11-4-1 : Good (V (sq 11 (sq 4 (sq 1 (generator (0 , tt))))))
      axis1′11-4-1 = step (sq 11 (sq 4 (sq 1 (generator (0 , tt))))) P.zero-term
        E.zero-term (sq 11 (sq 4 S₂))
        (first (sq 11 (sq 4 (sq 1 (generator (0 , tt))))) P.zero-term (P.At.equal (K 18) (P.square 11 (P.square 4 (P.square 1 e₁))) P.zero-term (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
        (pres1 (snd S.hom)) (λ { (0 , _) → refl ; (1 , _) → refl ; (2 , _) → refl ; (3 , _) → refl ; (4 , _) → refl ; (suc (suc (suc (suc (suc (_))))) , ()) })
        (after 24 11 (after 20 4 (van (0 , tt))))
      axis1′11-5 : Good (V (sq 11 (sq 5 (generator (0 , tt)))))
      axis1′11-5 = step (sq 11 (sq 5 (generator (0 , tt)))) (P.square 11 (P.square 5 (P.square 1 (P.generator (0 , tt)))))
        (KappaTopSection.choose (11 ∷ 5 ∷ 1 ∷ [])) E.zero-term
        (first (sq 11 (sq 5 (generator (0 , tt)))) (P.square 11 (P.square 5 (P.square 1 (P.generator (0 , tt))))) (P.At.equal (K 18) (P.square 11 (P.square 5 e₁)) (P.square 11 (P.square 5 (P.square 1 (P.generator (0 , tt))))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
        S.on11-5-1 (λ { (0 , _) → refl ; (1 , _) → refl ; (2 , _) → refl ; (3 , _) → refl ; (4 , _) → refl ; (suc (suc (suc (suc (suc (_))))) , ()) })
        refl
      axis1′12-3-1 : Good (V (sq 12 (sq 3 (sq 1 (generator (0 , tt))))))
      axis1′12-3-1 = step (sq 12 (sq 3 (sq 1 (generator (0 , tt))))) P.zero-term
        E.zero-term (sq 12 (sq 3 S₂))
        (first (sq 12 (sq 3 (sq 1 (generator (0 , tt))))) P.zero-term (P.At.equal (K 18) (P.square 12 (P.square 3 (P.square 1 e₁))) P.zero-term (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
        (pres1 (snd S.hom)) (λ { (0 , _) → refl ; (1 , _) → refl ; (2 , _) → refl ; (3 , _) → refl ; (4 , _) → refl ; (suc (suc (suc (suc (suc (_))))) , ()) })
        (after 23 12 (after 20 3 (van (0 , tt))))
      axis1′12-4 : Good (V (sq 12 (sq 4 (generator (0 , tt)))))
      axis1′12-4 = step (sq 12 (sq 4 (generator (0 , tt)))) (P.square 12 (P.square 4 (P.square 1 (P.generator (0 , tt)))))
        (KappaTopSection.choose (12 ∷ 4 ∷ 1 ∷ [])) E.zero-term
        (first (sq 12 (sq 4 (generator (0 , tt)))) (P.square 12 (P.square 4 (P.square 1 (P.generator (0 , tt))))) (P.At.equal (K 18) (P.square 12 (P.square 4 e₁)) (P.square 12 (P.square 4 (P.square 1 (P.generator (0 , tt))))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
        S.on12-4-1 (λ { (0 , _) → refl ; (1 , _) → refl ; (2 , _) → refl ; (3 , _) → refl ; (4 , _) → refl ; (suc (suc (suc (suc (suc (_))))) , ()) })
        refl
      axis1′13-2-1 : Good (V (sq 13 (sq 2 (sq 1 (generator (0 , tt))))))
      axis1′13-2-1 = step (sq 13 (sq 2 (sq 1 (generator (0 , tt))))) P.zero-term
        E.zero-term (sq 13 (sq 2 S₂))
        (first (sq 13 (sq 2 (sq 1 (generator (0 , tt))))) P.zero-term (P.At.equal (K 18) (P.square 13 (P.square 2 (P.square 1 e₁))) P.zero-term (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
        (pres1 (snd S.hom)) (λ { (0 , _) → refl ; (1 , _) → refl ; (2 , _) → refl ; (3 , _) → refl ; (4 , _) → refl ; (suc (suc (suc (suc (suc (_))))) , ()) })
        (after 22 13 (after 20 2 (van (0 , tt))))
      axis1′13-3 : Good (V (sq 13 (sq 3 (generator (0 , tt)))))
      axis1′13-3 = step (sq 13 (sq 3 (generator (0 , tt)))) (P.square 13 (P.square 3 (P.square 1 (P.generator (0 , tt)))))
        (KappaTopSection.choose (13 ∷ 3 ∷ 1 ∷ [])) E.zero-term
        (first (sq 13 (sq 3 (generator (0 , tt)))) (P.square 13 (P.square 3 (P.square 1 (P.generator (0 , tt))))) (P.At.equal (K 18) (P.square 13 (P.square 3 e₁)) (P.square 13 (P.square 3 (P.square 1 (P.generator (0 , tt))))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
        S.on13-3-1 (λ { (0 , _) → refl ; (1 , _) → refl ; (2 , _) → refl ; (3 , _) → refl ; (4 , _) → refl ; (suc (suc (suc (suc (suc (_))))) , ()) })
        refl
      axis1′14-2 : Good (V (sq 14 (sq 2 (generator (0 , tt)))))
      axis1′14-2 = step (sq 14 (sq 2 (generator (0 , tt)))) (P.square 14 (P.square 2 (P.square 1 (P.generator (0 , tt)))))
        (KappaTopSection.choose (14 ∷ 2 ∷ 1 ∷ [])) E.zero-term
        (first (sq 14 (sq 2 (generator (0 , tt)))) (P.square 14 (P.square 2 (P.square 1 (P.generator (0 , tt))))) (P.At.equal (K 18) (P.square 14 (P.square 2 e₁)) (P.square 14 (P.square 2 (P.square 1 (P.generator (0 , tt))))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
        S.on14-2-1 (λ { (0 , _) → refl ; (1 , _) → refl ; (2 , _) → refl ; (3 , _) → refl ; (4 , _) → refl ; (suc (suc (suc (suc (suc (_))))) , ()) })
        refl
      axis1′15-1 : Good (V (sq 15 (sq 1 (generator (0 , tt)))))
      axis1′15-1 = step (sq 15 (sq 1 (generator (0 , tt)))) P.zero-term
        E.zero-term (sq 15 S₂)
        (first (sq 15 (sq 1 (generator (0 , tt)))) P.zero-term (P.At.equal (K 18) (P.square 15 (P.square 1 e₁)) P.zero-term (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
        (pres1 (snd S.hom)) (λ { (0 , _) → refl ; (1 , _) → refl ; (2 , _) → refl ; (3 , _) → refl ; (4 , _) → refl ; (suc (suc (suc (suc (suc (_))))) , ()) })
        (after 20 15 (van (0 , tt)))
      axis1′16 : Good (V (sq 16 (generator (0 , tt))))
      axis1′16 = step (sq 16 (generator (0 , tt))) (P.square 16 (P.square 1 (P.generator (0 , tt))))
        (KappaTopSection.choose (16 ∷ 1 ∷ [])) E.zero-term
        (first (sq 16 (generator (0 , tt))) (P.square 16 (P.square 1 (P.generator (0 , tt)))) (P.At.equal (K 18) (P.square 16 e₁) (P.square 16 (P.square 1 (P.generator (0 , tt)))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
        S.on16-1 (λ { (0 , _) → refl ; (1 , _) → refl ; (2 , _) → refl ; (3 , _) → refl ; (4 , _) → refl ; (suc (suc (suc (suc (suc (_))))) , ()) })
        refl
      axis1 : (f : Z →∙ K 19) → ST.∣ f ∣₂ ≡ z (0 , tt) →
        (x : H 35 (K 19)) → Good (coHomFun∙ 35 f x)
      axis1 f p = Span.along 18 16 (2 , refl) f (z (0 , tt)) p Good prop base closed
        ( tested Good _ axis1′9-4-2-1
        , tested Good _ axis1′10-4-2
        , tested Good _ axis1′10-5-1
        , tested Good _ axis1′11-4-1
        , tested Good _ axis1′11-5
        , tested Good _ axis1′12-3-1
        , tested Good _ axis1′12-4
        , tested Good _ axis1′13-2-1
        , tested Good _ axis1′13-3
        , tested Good _ axis1′14-2
        , tested Good _ axis1′15-1
        , tested Good _ axis1′16
        , tt )
      axis3′8-4-2 : Good (V (sq 8 (sq 4 (sq 2 (generator (1 , tt))))))
      axis3′8-4-2 = step (sq 8 (sq 4 (sq 2 (generator (1 , tt))))) (P.sum (P.square 10 (P.square 4 (P.square 2 (P.square 1 (P.generator (0 , tt)))))) (P.sum (P.square 11 (P.square 4 (P.square 2 (P.generator (0 , tt))))) (P.sum (P.square 12 (P.square 4 (P.square 1 (P.generator (0 , tt))))) (P.sum (P.square 13 (P.square 3 (P.square 1 (P.generator (0 , tt))))) (P.sum (P.square 13 (P.square 4 (P.generator (0 , tt)))) (P.sum (P.square 14 (P.square 2 (P.square 1 (P.generator (0 , tt))))) (P.sum (P.square 15 (P.square 2 (P.generator (0 , tt)))) (P.sum (P.square 16 (P.square 1 (P.generator (0 , tt)))) (P.square 17 (P.generator (0 , tt)))))))))))
        ((KappaTopSection.choose (10 ∷ 4 ∷ 2 ∷ 1 ∷ [])) ⊕ ((KappaTopSection.choose (11 ∷ 4 ∷ 2 ∷ [])) ⊕ ((KappaTopSection.choose (12 ∷ 4 ∷ 1 ∷ [])) ⊕ ((KappaTopSection.choose (13 ∷ 3 ∷ 1 ∷ [])) ⊕ ((KappaTopSection.choose (13 ∷ 4 ∷ [])) ⊕ ((KappaTopSection.choose (14 ∷ 2 ∷ 1 ∷ [])) ⊕ ((KappaTopSection.choose (15 ∷ 2 ∷ [])) ⊕ ((KappaTopSection.choose (16 ∷ 1 ∷ [])) ⊕ (KappaTopSection.choose (17 ∷ [])))))))))) E.zero-term
        (first (sq 8 (sq 4 (sq 2 (generator (1 , tt))))) (P.sum (P.square 10 (P.square 4 (P.square 2 (P.square 1 (P.generator (0 , tt)))))) (P.sum (P.square 11 (P.square 4 (P.square 2 (P.generator (0 , tt))))) (P.sum (P.square 12 (P.square 4 (P.square 1 (P.generator (0 , tt))))) (P.sum (P.square 13 (P.square 3 (P.square 1 (P.generator (0 , tt))))) (P.sum (P.square 13 (P.square 4 (P.generator (0 , tt)))) (P.sum (P.square 14 (P.square 2 (P.square 1 (P.generator (0 , tt))))) (P.sum (P.square 15 (P.square 2 (P.generator (0 , tt)))) (P.sum (P.square 16 (P.square 1 (P.generator (0 , tt)))) (P.square 17 (P.generator (0 , tt))))))))))) (P.At.equal (K 18) (P.square 8 (P.square 4 (P.square 2 e₃))) (P.sum (P.square 10 (P.square 4 (P.square 2 (P.square 1 (P.generator (0 , tt)))))) (P.sum (P.square 11 (P.square 4 (P.square 2 (P.generator (0 , tt))))) (P.sum (P.square 12 (P.square 4 (P.square 1 (P.generator (0 , tt))))) (P.sum (P.square 13 (P.square 3 (P.square 1 (P.generator (0 , tt))))) (P.sum (P.square 13 (P.square 4 (P.generator (0 , tt)))) (P.sum (P.square 14 (P.square 2 (P.square 1 (P.generator (0 , tt))))) (P.sum (P.square 15 (P.square 2 (P.generator (0 , tt)))) (P.sum (P.square 16 (P.square 1 (P.generator (0 , tt)))) (P.square 17 (P.generator (0 , tt))))))))))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
        (add S.on10-4-2-1 (add S.on11-4-2 (add S.on12-4-1 (add S.on13-3-1 (add S.on13-4 (add S.on14-2-1 (add S.on15-2 (add S.on16-1 S.on17)))))))) (λ { (0 , _) → refl ; (1 , _) → refl ; (2 , _) → refl ; (3 , _) → refl ; (4 , _) → refl ; (suc (suc (suc (suc (suc (_))))) , ()) })
        refl
      axis3′9-4-1 : Good (V (sq 9 (sq 4 (sq 1 (generator (1 , tt))))))
      axis3′9-4-1 = step (sq 9 (sq 4 (sq 1 (generator (1 , tt))))) P.zero-term
        E.zero-term (sq 9 (sq 4 S₄))
        (first (sq 9 (sq 4 (sq 1 (generator (1 , tt))))) P.zero-term (P.At.equal (K 18) (P.square 9 (P.square 4 (P.square 1 e₃))) P.zero-term (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
        (pres1 (snd S.hom)) (λ { (0 , _) → refl ; (1 , _) → refl ; (2 , _) → refl ; (3 , _) → refl ; (4 , _) → refl ; (suc (suc (suc (suc (suc (_))))) , ()) })
        (after 26 9 (after 22 4 (van (1 , tt))))
      axis3′10-3-1 : Good (V (sq 10 (sq 3 (sq 1 (generator (1 , tt))))))
      axis3′10-3-1 = step (sq 10 (sq 3 (sq 1 (generator (1 , tt))))) P.zero-term
        E.zero-term (sq 10 (sq 3 S₄))
        (first (sq 10 (sq 3 (sq 1 (generator (1 , tt))))) P.zero-term (P.At.equal (K 18) (P.square 10 (P.square 3 (P.square 1 e₃))) P.zero-term (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
        (pres1 (snd S.hom)) (λ { (0 , _) → refl ; (1 , _) → refl ; (2 , _) → refl ; (3 , _) → refl ; (4 , _) → refl ; (suc (suc (suc (suc (suc (_))))) , ()) })
        (after 25 10 (after 22 3 (van (1 , tt))))
      axis3′10-4 : Good (V (sq 10 (sq 4 (generator (1 , tt)))))
      axis3′10-4 = step (sq 10 (sq 4 (generator (1 , tt)))) (P.square 10 (P.square 5 (P.square 2 (P.generator (0 , tt)))))
        (KappaTopSection.choose (10 ∷ 5 ∷ 2 ∷ [])) E.zero-term
        (first (sq 10 (sq 4 (generator (1 , tt)))) (P.square 10 (P.square 5 (P.square 2 (P.generator (0 , tt))))) (P.At.equal (K 18) (P.square 10 (P.square 4 e₃)) (P.square 10 (P.square 5 (P.square 2 (P.generator (0 , tt))))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
        S.on10-5-2 (λ { (0 , _) → refl ; (1 , _) → refl ; (2 , _) → refl ; (3 , _) → refl ; (4 , _) → refl ; (suc (suc (suc (suc (suc (_))))) , ()) })
        refl
      axis3′11-2-1 : Good (V (sq 11 (sq 2 (sq 1 (generator (1 , tt))))))
      axis3′11-2-1 = step (sq 11 (sq 2 (sq 1 (generator (1 , tt))))) P.zero-term
        E.zero-term (sq 11 (sq 2 S₄))
        (first (sq 11 (sq 2 (sq 1 (generator (1 , tt))))) P.zero-term (P.At.equal (K 18) (P.square 11 (P.square 2 (P.square 1 e₃))) P.zero-term (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
        (pres1 (snd S.hom)) (λ { (0 , _) → refl ; (1 , _) → refl ; (2 , _) → refl ; (3 , _) → refl ; (4 , _) → refl ; (suc (suc (suc (suc (suc (_))))) , ()) })
        (after 24 11 (after 22 2 (van (1 , tt))))
      axis3′11-3 : Good (V (sq 11 (sq 3 (generator (1 , tt)))))
      axis3′11-3 = step (sq 11 (sq 3 (generator (1 , tt)))) (P.square 11 (P.square 5 (P.square 1 (P.generator (0 , tt)))))
        (KappaTopSection.choose (11 ∷ 5 ∷ 1 ∷ [])) (sq 11 (sq 1 S₅))
        (first (sq 11 (sq 3 (generator (1 , tt)))) (P.square 11 (P.square 5 (P.square 1 (P.generator (0 , tt))))) (P.At.equal (K 18) (P.square 11 (P.square 3 e₃)) (P.square 11 (P.square 5 (P.square 1 (P.generator (0 , tt))))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
        S.on11-5-1 (λ { (0 , _) → refl ; (1 , _) → refl ; (2 , _) → refl ; (3 , _) → refl ; (4 , _) → refl ; (suc (suc (suc (suc (suc (_))))) , ()) })
        (after 24 11 (after 23 1 (van (2 , tt))))
      axis3′12-2 : Good (V (sq 12 (sq 2 (generator (1 , tt)))))
      axis3′12-2 = step (sq 12 (sq 2 (generator (1 , tt)))) (P.sum (P.square 12 (P.square 4 (P.square 1 (P.generator (0 , tt))))) (P.square 12 (P.square 5 (P.generator (0 , tt)))))
        ((KappaTopSection.choose (12 ∷ 4 ∷ 1 ∷ [])) ⊕ (KappaTopSection.choose (12 ∷ 5 ∷ []))) E.zero-term
        (first (sq 12 (sq 2 (generator (1 , tt)))) (P.sum (P.square 12 (P.square 4 (P.square 1 (P.generator (0 , tt))))) (P.square 12 (P.square 5 (P.generator (0 , tt))))) (P.At.equal (K 18) (P.square 12 (P.square 2 e₃)) (P.sum (P.square 12 (P.square 4 (P.square 1 (P.generator (0 , tt))))) (P.square 12 (P.square 5 (P.generator (0 , tt))))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
        (add S.on12-4-1 S.on12-5) (λ { (0 , _) → refl ; (1 , _) → refl ; (2 , _) → refl ; (3 , _) → refl ; (4 , _) → refl ; (suc (suc (suc (suc (suc (_))))) , ()) })
        refl
      axis3′13-1 : Good (V (sq 13 (sq 1 (generator (1 , tt)))))
      axis3′13-1 = step (sq 13 (sq 1 (generator (1 , tt)))) P.zero-term
        E.zero-term (sq 13 S₄)
        (first (sq 13 (sq 1 (generator (1 , tt)))) P.zero-term (P.At.equal (K 18) (P.square 13 (P.square 1 e₃)) P.zero-term (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
        (pres1 (snd S.hom)) (λ { (0 , _) → refl ; (1 , _) → refl ; (2 , _) → refl ; (3 , _) → refl ; (4 , _) → refl ; (suc (suc (suc (suc (suc (_))))) , ()) })
        (after 22 13 (van (1 , tt)))
      axis3′14 : Good (V (sq 14 (generator (1 , tt))))
      axis3′14 = step (sq 14 (generator (1 , tt))) (P.square 14 (P.square 3 (P.generator (0 , tt))))
        (KappaTopSection.choose (14 ∷ 3 ∷ [])) E.zero-term
        (first (sq 14 (generator (1 , tt))) (P.square 14 (P.square 3 (P.generator (0 , tt)))) (P.At.equal (K 18) (P.square 14 e₃) (P.square 14 (P.square 3 (P.generator (0 , tt)))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
        S.on14-3 (λ { (0 , _) → refl ; (1 , _) → refl ; (2 , _) → refl ; (3 , _) → refl ; (4 , _) → refl ; (suc (suc (suc (suc (suc (_))))) , ()) })
        refl
      axis3 : (f : Z →∙ K 21) → ST.∣ f ∣₂ ≡ z (1 , tt) →
        (x : H 35 (K 21)) → Good (coHomFun∙ 35 f x)
      axis3 f p = Span.along 20 14 (6 , refl) f (z (1 , tt)) p Good prop base closed
        ( tested Good _ axis3′8-4-2
        , tested Good _ axis3′9-4-1
        , tested Good _ axis3′10-3-1
        , tested Good _ axis3′10-4
        , tested Good _ axis3′11-2-1
        , tested Good _ axis3′11-3
        , tested Good _ axis3′12-2
        , tested Good _ axis3′13-1
        , tested Good _ axis3′14
        , tt )
      axis4′8-4-1 : Good (V (sq 8 (sq 4 (sq 1 (generator (2 , tt))))))
      axis4′8-4-1 = step (sq 8 (sq 4 (sq 1 (generator (2 , tt))))) (P.sum (P.square 11 (P.square 4 (P.square 2 (P.generator (0 , tt))))) (P.sum (P.square 12 (P.square 4 (P.square 1 (P.generator (0 , tt))))) (P.sum (P.square 13 (P.square 3 (P.square 1 (P.generator (0 , tt))))) (P.sum (P.square 13 (P.square 4 (P.generator (0 , tt)))) (P.sum (P.square 14 (P.square 2 (P.square 1 (P.generator (0 , tt))))) (P.sum (P.square 15 (P.square 2 (P.generator (0 , tt)))) (P.sum (P.square 16 (P.square 1 (P.generator (0 , tt)))) (P.square 17 (P.generator (0 , tt))))))))))
        ((KappaTopSection.choose (11 ∷ 4 ∷ 2 ∷ [])) ⊕ ((KappaTopSection.choose (12 ∷ 4 ∷ 1 ∷ [])) ⊕ ((KappaTopSection.choose (13 ∷ 3 ∷ 1 ∷ [])) ⊕ ((KappaTopSection.choose (13 ∷ 4 ∷ [])) ⊕ ((KappaTopSection.choose (14 ∷ 2 ∷ 1 ∷ [])) ⊕ ((KappaTopSection.choose (15 ∷ 2 ∷ [])) ⊕ ((KappaTopSection.choose (16 ∷ 1 ∷ [])) ⊕ (KappaTopSection.choose (17 ∷ []))))))))) ((sq 8 (sq 4 S₅)) ⊕ ((sq 13 (sq 2 S₂)) ⊕ ((sq 12 (sq 3 S₂)) ⊕ (sq 11 (sq 4 S₂)))))
        (first (sq 8 (sq 4 (sq 1 (generator (2 , tt))))) (P.sum (P.square 11 (P.square 4 (P.square 2 (P.generator (0 , tt))))) (P.sum (P.square 12 (P.square 4 (P.square 1 (P.generator (0 , tt))))) (P.sum (P.square 13 (P.square 3 (P.square 1 (P.generator (0 , tt))))) (P.sum (P.square 13 (P.square 4 (P.generator (0 , tt)))) (P.sum (P.square 14 (P.square 2 (P.square 1 (P.generator (0 , tt))))) (P.sum (P.square 15 (P.square 2 (P.generator (0 , tt)))) (P.sum (P.square 16 (P.square 1 (P.generator (0 , tt)))) (P.square 17 (P.generator (0 , tt)))))))))) (P.At.equal (K 18) (P.square 8 (P.square 4 (P.square 1 e₄))) (P.sum (P.square 11 (P.square 4 (P.square 2 (P.generator (0 , tt))))) (P.sum (P.square 12 (P.square 4 (P.square 1 (P.generator (0 , tt))))) (P.sum (P.square 13 (P.square 3 (P.square 1 (P.generator (0 , tt))))) (P.sum (P.square 13 (P.square 4 (P.generator (0 , tt)))) (P.sum (P.square 14 (P.square 2 (P.square 1 (P.generator (0 , tt))))) (P.sum (P.square 15 (P.square 2 (P.generator (0 , tt)))) (P.sum (P.square 16 (P.square 1 (P.generator (0 , tt)))) (P.square 17 (P.generator (0 , tt)))))))))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
        (add S.on11-4-2 (add S.on12-4-1 (add S.on13-3-1 (add S.on13-4 (add S.on14-2-1 (add S.on15-2 (add S.on16-1 S.on17))))))) (λ { (0 , _) → refl ; (1 , _) → refl ; (2 , _) → refl ; (3 , _) → refl ; (4 , _) → refl ; (suc (suc (suc (suc (suc (_))))) , ()) })
        (zero (after 27 8 (after 23 4 (van (2 , tt)))) (zero (after 22 13 (after 20 2 (van (0 , tt)))) (zero (after 23 12 (after 20 3 (van (0 , tt)))) (after 24 11 (after 20 4 (van (0 , tt)))))))
      axis4′9-3-1 : Good (V (sq 9 (sq 3 (sq 1 (generator (2 , tt))))))
      axis4′9-3-1 = step (sq 9 (sq 3 (sq 1 (generator (2 , tt))))) (P.square 13 (P.square 3 (P.square 1 (P.generator (0 , tt)))))
        (KappaTopSection.choose (13 ∷ 3 ∷ 1 ∷ [])) (sq 9 (sq 3 S₅))
        (first (sq 9 (sq 3 (sq 1 (generator (2 , tt))))) (P.square 13 (P.square 3 (P.square 1 (P.generator (0 , tt))))) (P.At.equal (K 18) (P.square 9 (P.square 3 (P.square 1 e₄))) (P.square 13 (P.square 3 (P.square 1 (P.generator (0 , tt))))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
        S.on13-3-1 (λ { (0 , _) → refl ; (1 , _) → refl ; (2 , _) → refl ; (3 , _) → refl ; (4 , _) → refl ; (suc (suc (suc (suc (suc (_))))) , ()) })
        (after 26 9 (after 23 3 (van (2 , tt))))
      axis4′9-4 : Good (V (sq 9 (sq 4 (generator (2 , tt)))))
      axis4′9-4 = step (sq 9 (sq 4 (generator (2 , tt)))) (P.sum (P.square 11 (P.square 4 (P.square 2 (P.generator (0 , tt))))) (P.square 13 (P.square 3 (P.square 1 (P.generator (0 , tt))))))
        ((KappaTopSection.choose (11 ∷ 4 ∷ 2 ∷ [])) ⊕ (KappaTopSection.choose (13 ∷ 3 ∷ 1 ∷ []))) E.zero-term
        (first (sq 9 (sq 4 (generator (2 , tt)))) (P.sum (P.square 11 (P.square 4 (P.square 2 (P.generator (0 , tt))))) (P.square 13 (P.square 3 (P.square 1 (P.generator (0 , tt)))))) (P.At.equal (K 18) (P.square 9 (P.square 4 e₄)) (P.sum (P.square 11 (P.square 4 (P.square 2 (P.generator (0 , tt))))) (P.square 13 (P.square 3 (P.square 1 (P.generator (0 , tt)))))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
        (add S.on11-4-2 S.on13-3-1) (λ { (0 , _) → refl ; (1 , _) → refl ; (2 , _) → refl ; (3 , _) → refl ; (4 , _) → refl ; (suc (suc (suc (suc (suc (_))))) , ()) })
        refl
      axis4′10-2-1 : Good (V (sq 10 (sq 2 (sq 1 (generator (2 , tt))))))
      axis4′10-2-1 = step (sq 10 (sq 2 (sq 1 (generator (2 , tt))))) (P.square 11 (P.square 5 (P.square 1 (P.generator (0 , tt)))))
        (KappaTopSection.choose (11 ∷ 5 ∷ 1 ∷ [])) ((sq 10 (sq 2 S₅)) ⊕ ((sq 10 (sq 3 S₄)) ⊕ (sq 10 (sq 5 S₂))))
        (first (sq 10 (sq 2 (sq 1 (generator (2 , tt))))) (P.square 11 (P.square 5 (P.square 1 (P.generator (0 , tt))))) (P.At.equal (K 18) (P.square 10 (P.square 2 (P.square 1 e₄))) (P.square 11 (P.square 5 (P.square 1 (P.generator (0 , tt))))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
        S.on11-5-1 (λ { (0 , _) → refl ; (1 , _) → refl ; (2 , _) → refl ; (3 , _) → refl ; (4 , _) → refl ; (suc (suc (suc (suc (suc (_))))) , ()) })
        (zero (after 25 10 (after 23 2 (van (2 , tt)))) (zero (after 25 10 (after 22 3 (van (1 , tt)))) (after 25 10 (after 20 5 (van (0 , tt))))))
      axis4′10-3 : Good (V (sq 10 (sq 3 (generator (2 , tt)))))
      axis4′10-3 = step (sq 10 (sq 3 (generator (2 , tt)))) (P.sum (P.square 12 (P.square 5 (P.generator (0 , tt)))) (P.square 13 (P.square 4 (P.generator (0 , tt)))))
        ((KappaTopSection.choose (12 ∷ 5 ∷ [])) ⊕ (KappaTopSection.choose (13 ∷ 4 ∷ []))) E.zero-term
        (first (sq 10 (sq 3 (generator (2 , tt)))) (P.sum (P.square 12 (P.square 5 (P.generator (0 , tt)))) (P.square 13 (P.square 4 (P.generator (0 , tt))))) (P.At.equal (K 18) (P.square 10 (P.square 3 e₄)) (P.sum (P.square 12 (P.square 5 (P.generator (0 , tt)))) (P.square 13 (P.square 4 (P.generator (0 , tt))))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
        (add S.on12-5 S.on13-4) (λ { (0 , _) → refl ; (1 , _) → refl ; (2 , _) → refl ; (3 , _) → refl ; (4 , _) → refl ; (suc (suc (suc (suc (suc (_))))) , ()) })
        refl
      axis4′11-2 : Good (V (sq 11 (sq 2 (generator (2 , tt)))))
      axis4′11-2 = step (sq 11 (sq 2 (generator (2 , tt)))) (P.square 11 (P.square 5 (P.square 1 (P.generator (0 , tt)))))
        (KappaTopSection.choose (11 ∷ 5 ∷ 1 ∷ [])) ((sq 7 (sq 2 S₈)) ⊕ ((sq 7 (sq 3 S₇)) ⊕ ((sq 11 (sq 1 S₅)) ⊕ ((sq 9 (sq 3 S₅)) ⊕ (sq 13 S₄)))))
        (first (sq 11 (sq 2 (generator (2 , tt)))) (P.square 11 (P.square 5 (P.square 1 (P.generator (0 , tt))))) (P.At.equal (K 18) (P.square 11 (P.square 2 e₄)) (P.square 11 (P.square 5 (P.square 1 (P.generator (0 , tt))))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
        S.on11-5-1 (λ { (0 , _) → refl ; (1 , _) → refl ; (2 , _) → refl ; (3 , _) → refl ; (4 , _) → refl ; (suc (suc (suc (suc (suc (_))))) , ()) })
        (zero (after 28 7 (after 26 2 (van (4 , tt)))) (zero (after 28 7 (after 25 3 (van (3 , tt)))) (zero (after 24 11 (after 23 1 (van (2 , tt)))) (zero (after 26 9 (after 23 3 (van (2 , tt)))) (after 22 13 (van (1 , tt)))))))
      axis4′12-1 : Good (V (sq 12 (sq 1 (generator (2 , tt)))))
      axis4′12-1 = step (sq 12 (sq 1 (generator (2 , tt)))) (P.square 12 (P.square 5 (P.generator (0 , tt))))
        (KappaTopSection.choose (12 ∷ 5 ∷ [])) (sq 12 S₅)
        (first (sq 12 (sq 1 (generator (2 , tt)))) (P.square 12 (P.square 5 (P.generator (0 , tt)))) (P.At.equal (K 18) (P.square 12 (P.square 1 e₄)) (P.square 12 (P.square 5 (P.generator (0 , tt)))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
        S.on12-5 (λ { (0 , _) → refl ; (1 , _) → refl ; (2 , _) → refl ; (3 , _) → refl ; (4 , _) → refl ; (suc (suc (suc (suc (suc (_))))) , ()) })
        (after 23 12 (van (2 , tt)))
      axis4′13 : Good (V (sq 13 (generator (2 , tt))))
      axis4′13 = step (sq 13 (generator (2 , tt))) (P.square 13 (P.square 4 (P.generator (0 , tt))))
        (KappaTopSection.choose (13 ∷ 4 ∷ [])) ((sq 6 (sq 3 S₈)) ⊕ ((sq 12 S₅) ⊕ ((sq 13 (sq 2 S₂)) ⊕ (sq 12 (sq 3 S₂)))))
        (first (sq 13 (generator (2 , tt))) (P.square 13 (P.square 4 (P.generator (0 , tt)))) (P.At.equal (K 18) (P.square 13 e₄) (P.square 13 (P.square 4 (P.generator (0 , tt)))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
        S.on13-4 (λ { (0 , _) → refl ; (1 , _) → refl ; (2 , _) → refl ; (3 , _) → refl ; (4 , _) → refl ; (suc (suc (suc (suc (suc (_))))) , ()) })
        (zero (after 29 6 (after 26 3 (van (4 , tt)))) (zero (after 23 12 (van (2 , tt))) (zero (after 22 13 (after 20 2 (van (0 , tt)))) (after 23 12 (after 20 3 (van (0 , tt)))))))
      axis4 : (f : Z →∙ K 22) → ST.∣ f ∣₂ ≡ z (2 , tt) →
        (x : H 35 (K 22)) → Good (coHomFun∙ 35 f x)
      axis4 f p = Span.along 21 13 (8 , refl) f (z (2 , tt)) p Good prop base closed
        ( tested Good _ axis4′8-4-1
        , tested Good _ axis4′9-3-1
        , tested Good _ axis4′9-4
        , tested Good _ axis4′10-2-1
        , tested Good _ axis4′10-3
        , tested Good _ axis4′11-2
        , tested Good _ axis4′12-1
        , tested Good _ axis4′13
        , tt )
      axis6′7-3-1 : Good (V (sq 7 (sq 3 (sq 1 (generator (3 , tt))))))
      axis6′7-3-1 = step (sq 7 (sq 3 (sq 1 (generator (3 , tt))))) (P.square 11 (P.square 5 (P.square 1 (P.generator (0 , tt)))))
        (KappaTopSection.choose (11 ∷ 5 ∷ 1 ∷ [])) ((sq 7 (sq 3 S₇)) ⊕ ((sq 11 (sq 1 S₅)) ⊕ (sq 13 S₄)))
        (first (sq 7 (sq 3 (sq 1 (generator (3 , tt))))) (P.square 11 (P.square 5 (P.square 1 (P.generator (0 , tt))))) (P.At.equal (K 18) (P.square 7 (P.square 3 (P.square 1 e₆))) (P.square 11 (P.square 5 (P.square 1 (P.generator (0 , tt))))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
        S.on11-5-1 (λ { (0 , _) → refl ; (1 , _) → refl ; (2 , _) → refl ; (3 , _) → refl ; (4 , _) → refl ; (suc (suc (suc (suc (suc (_))))) , ()) })
        (zero (after 28 7 (after 25 3 (van (3 , tt)))) (zero (after 24 11 (after 23 1 (van (2 , tt)))) (after 22 13 (van (1 , tt)))))
      axis6′8-2-1 : Good (V (sq 8 (sq 2 (sq 1 (generator (3 , tt))))))
      axis6′8-2-1 = step (sq 8 (sq 2 (sq 1 (generator (3 , tt))))) (P.sum (P.square 10 (P.square 5 (P.square 2 (P.generator (0 , tt))))) (P.square 11 (P.square 5 (P.square 1 (P.generator (0 , tt))))))
        ((KappaTopSection.choose (10 ∷ 5 ∷ 2 ∷ [])) ⊕ (KappaTopSection.choose (11 ∷ 5 ∷ 1 ∷ []))) ((sq 8 (sq 2 S₇)) ⊕ ((sq 11 (sq 1 S₅)) ⊕ (sq 9 (sq 4 S₄))))
        (first (sq 8 (sq 2 (sq 1 (generator (3 , tt))))) (P.sum (P.square 10 (P.square 5 (P.square 2 (P.generator (0 , tt))))) (P.square 11 (P.square 5 (P.square 1 (P.generator (0 , tt)))))) (P.At.equal (K 18) (P.square 8 (P.square 2 (P.square 1 e₆))) (P.sum (P.square 10 (P.square 5 (P.square 2 (P.generator (0 , tt))))) (P.square 11 (P.square 5 (P.square 1 (P.generator (0 , tt)))))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
        (add S.on10-5-2 S.on11-5-1) (λ { (0 , _) → refl ; (1 , _) → refl ; (2 , _) → refl ; (3 , _) → refl ; (4 , _) → refl ; (suc (suc (suc (suc (suc (_))))) , ()) })
        (zero (after 27 8 (after 25 2 (van (3 , tt)))) (zero (after 24 11 (after 23 1 (van (2 , tt)))) (after 26 9 (after 22 4 (van (1 , tt))))))
      axis6′8-3 : Good (V (sq 8 (sq 3 (generator (3 , tt)))))
      axis6′8-3 = step (sq 8 (sq 3 (generator (3 , tt)))) (P.sum (P.square 11 (P.square 4 (P.square 2 (P.generator (0 , tt))))) (P.square 13 (P.square 3 (P.square 1 (P.generator (0 , tt))))))
        ((KappaTopSection.choose (11 ∷ 4 ∷ 2 ∷ [])) ⊕ (KappaTopSection.choose (13 ∷ 3 ∷ 1 ∷ []))) (sq 8 (sq 1 S₈))
        (first (sq 8 (sq 3 (generator (3 , tt)))) (P.sum (P.square 11 (P.square 4 (P.square 2 (P.generator (0 , tt))))) (P.square 13 (P.square 3 (P.square 1 (P.generator (0 , tt)))))) (P.At.equal (K 18) (P.square 8 (P.square 3 e₆)) (P.sum (P.square 11 (P.square 4 (P.square 2 (P.generator (0 , tt))))) (P.square 13 (P.square 3 (P.square 1 (P.generator (0 , tt)))))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
        (add S.on11-4-2 S.on13-3-1) (λ { (0 , _) → refl ; (1 , _) → refl ; (2 , _) → refl ; (3 , _) → refl ; (4 , _) → refl ; (suc (suc (suc (suc (suc (_))))) , ()) })
        (after 27 8 (after 26 1 (van (4 , tt))))
      axis6′9-2 : Good (V (sq 9 (sq 2 (generator (3 , tt)))))
      axis6′9-2 = step (sq 9 (sq 2 (generator (3 , tt)))) (P.square 11 (P.square 4 (P.square 2 (P.generator (0 , tt)))))
        (KappaTopSection.choose (11 ∷ 4 ∷ 2 ∷ [])) ((sq 8 (sq 1 S₈)) ⊕ ((sq 6 (sq 2 (sq 1 S₈))) ⊕ ((sq 7 (sq 3 S₇)) ⊕ ((sq 11 (sq 1 S₅)) ⊕ ((sq 10 (sq 2 S₅)) ⊕ ((sq 9 (sq 3 S₅)) ⊕ ((sq 13 S₄) ⊕ ((sq 10 (sq 3 S₄)) ⊕ (sq 10 (sq 5 S₂))))))))))
        (first (sq 9 (sq 2 (generator (3 , tt)))) (P.square 11 (P.square 4 (P.square 2 (P.generator (0 , tt))))) (P.At.equal (K 18) (P.square 9 (P.square 2 e₆)) (P.square 11 (P.square 4 (P.square 2 (P.generator (0 , tt))))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
        S.on11-4-2 (λ { (0 , _) → refl ; (1 , _) → refl ; (2 , _) → refl ; (3 , _) → refl ; (4 , _) → refl ; (suc (suc (suc (suc (suc (_))))) , ()) })
        (zero (after 27 8 (after 26 1 (van (4 , tt)))) (zero (after 29 6 (after 27 2 (after 26 1 (van (4 , tt))))) (zero (after 28 7 (after 25 3 (van (3 , tt)))) (zero (after 24 11 (after 23 1 (van (2 , tt)))) (zero (after 25 10 (after 23 2 (van (2 , tt)))) (zero (after 26 9 (after 23 3 (van (2 , tt)))) (zero (after 22 13 (van (1 , tt))) (zero (after 25 10 (after 22 3 (van (1 , tt)))) (after 25 10 (after 20 5 (van (0 , tt))))))))))))
      axis6′10-1 : Good (V (sq 10 (sq 1 (generator (3 , tt)))))
      axis6′10-1 = step (sq 10 (sq 1 (generator (3 , tt)))) (P.square 10 (P.square 5 (P.square 2 (P.generator (0 , tt)))))
        (KappaTopSection.choose (10 ∷ 5 ∷ 2 ∷ [])) (sq 10 S₇)
        (first (sq 10 (sq 1 (generator (3 , tt)))) (P.square 10 (P.square 5 (P.square 2 (P.generator (0 , tt))))) (P.At.equal (K 18) (P.square 10 (P.square 1 e₆)) (P.square 10 (P.square 5 (P.square 2 (P.generator (0 , tt))))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
        S.on10-5-2 (λ { (0 , _) → refl ; (1 , _) → refl ; (2 , _) → refl ; (3 , _) → refl ; (4 , _) → refl ; (suc (suc (suc (suc (suc (_))))) , ()) })
        (after 25 10 (van (3 , tt)))
      axis6′11 : Good (V (sq 11 (generator (3 , tt))))
      axis6′11 = step (sq 11 (generator (3 , tt))) (P.square 11 (P.square 4 (P.square 2 (P.generator (0 , tt)))))
        (KappaTopSection.choose (11 ∷ 4 ∷ 2 ∷ [])) ((sq 5 (sq 2 S₁₀)) ⊕ ((sq 8 (sq 1 S₈)) ⊕ ((sq 6 (sq 2 (sq 1 S₈))) ⊕ ((sq 7 (sq 3 S₇)) ⊕ ((sq 11 (sq 1 S₅)) ⊕ ((sq 10 (sq 2 S₅)) ⊕ ((sq 9 (sq 3 S₅)) ⊕ ((sq 13 S₄) ⊕ ((sq 11 (sq 2 S₄)) ⊕ ((sq 10 (sq 3 S₄)) ⊕ (sq 10 (sq 5 S₂))))))))))))
        (first (sq 11 (generator (3 , tt))) (P.square 11 (P.square 4 (P.square 2 (P.generator (0 , tt))))) (P.At.equal (K 18) (P.square 11 e₆) (P.square 11 (P.square 4 (P.square 2 (P.generator (0 , tt))))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
        S.on11-4-2 (λ { (0 , _) → refl ; (1 , _) → refl ; (2 , _) → refl ; (3 , _) → refl ; (4 , _) → refl ; (suc (suc (suc (suc (suc (_))))) , ()) })
        (zero (after 30 5 (after 28 2 (van (6 , tt)))) (zero (after 27 8 (after 26 1 (van (4 , tt)))) (zero (after 29 6 (after 27 2 (after 26 1 (van (4 , tt))))) (zero (after 28 7 (after 25 3 (van (3 , tt)))) (zero (after 24 11 (after 23 1 (van (2 , tt)))) (zero (after 25 10 (after 23 2 (van (2 , tt)))) (zero (after 26 9 (after 23 3 (van (2 , tt)))) (zero (after 22 13 (van (1 , tt))) (zero (after 24 11 (after 22 2 (van (1 , tt)))) (zero (after 25 10 (after 22 3 (van (1 , tt)))) (after 25 10 (after 20 5 (van (0 , tt))))))))))))))
      axis6 : (f : Z →∙ K 24) → ST.∣ f ∣₂ ≡ z (3 , tt) →
        (x : H 35 (K 24)) → Good (coHomFun∙ 35 f x)
      axis6 f p = Span.along 23 11 (12 , refl) f (z (3 , tt)) p Good prop base closed
        ( tested Good _ axis6′7-3-1
        , tested Good _ axis6′8-2-1
        , tested Good _ axis6′8-3
        , tested Good _ axis6′9-2
        , tested Good _ axis6′10-1
        , tested Good _ axis6′11
        , tt )
      axis8′6-2-1 : Good (V (sq 6 (sq 2 (sq 1 (generator (4 , tt))))))
      axis8′6-2-1 = step (sq 6 (sq 2 (sq 1 (generator (4 , tt))))) (P.sum (P.square 13 (P.square 3 (P.square 1 (P.generator (0 , tt))))) (P.square 14 (P.square 2 (P.square 1 (P.generator (0 , tt))))))
        ((KappaTopSection.choose (13 ∷ 3 ∷ 1 ∷ [])) ⊕ (KappaTopSection.choose (14 ∷ 2 ∷ 1 ∷ []))) ((sq 6 (sq 2 S₉)) ⊕ ((sq 11 (sq 1 S₅)) ⊕ ((sq 10 (sq 2 S₅)) ⊕ ((sq 9 (sq 3 S₅)) ⊕ ((sq 13 (sq 2 S₂)) ⊕ (sq 12 (sq 3 S₂)))))))
        (first (sq 6 (sq 2 (sq 1 (generator (4 , tt))))) (P.sum (P.square 13 (P.square 3 (P.square 1 (P.generator (0 , tt))))) (P.square 14 (P.square 2 (P.square 1 (P.generator (0 , tt)))))) (P.At.equal (K 18) (P.square 6 (P.square 2 (P.square 1 e₈))) (P.sum (P.square 13 (P.square 3 (P.square 1 (P.generator (0 , tt))))) (P.square 14 (P.square 2 (P.square 1 (P.generator (0 , tt)))))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
        (add S.on13-3-1 S.on14-2-1) (λ { (0 , _) → refl ; (1 , _) → refl ; (2 , _) → refl ; (3 , _) → refl ; (4 , _) → refl ; (suc (suc (suc (suc (suc (_))))) , ()) })
        (zero (after 29 6 (after 27 2 (van (5 , tt)))) (zero (after 24 11 (after 23 1 (van (2 , tt)))) (zero (after 25 10 (after 23 2 (van (2 , tt)))) (zero (after 26 9 (after 23 3 (van (2 , tt)))) (zero (after 22 13 (after 20 2 (van (0 , tt)))) (after 23 12 (after 20 3 (van (0 , tt)))))))))
      axis8′6-3 : Good (V (sq 6 (sq 3 (generator (4 , tt)))))
      axis8′6-3 = step (sq 6 (sq 3 (generator (4 , tt)))) (P.square 14 (P.square 3 (P.generator (0 , tt))))
        (KappaTopSection.choose (14 ∷ 3 ∷ [])) ((sq 6 S₁₁) ⊕ ((sq 9 (sq 3 S₅)) ⊕ ((sq 13 S₄) ⊕ ((sq 10 (sq 3 S₄)) ⊕ (sq 10 (sq 5 S₂))))))
        (first (sq 6 (sq 3 (generator (4 , tt)))) (P.square 14 (P.square 3 (P.generator (0 , tt)))) (P.At.equal (K 18) (P.square 6 (P.square 3 e₈)) (P.square 14 (P.square 3 (P.generator (0 , tt)))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
        S.on14-3 (λ { (0 , _) → refl ; (1 , _) → refl ; (2 , _) → refl ; (3 , _) → refl ; (4 , _) → refl ; (suc (suc (suc (suc (suc (_))))) , ()) })
        (zero (after 29 6 (van (7 , tt))) (zero (after 26 9 (after 23 3 (van (2 , tt)))) (zero (after 22 13 (van (1 , tt))) (zero (after 25 10 (after 22 3 (van (1 , tt)))) (after 25 10 (after 20 5 (van (0 , tt))))))))
      axis8′7-2 : Good (V (sq 7 (sq 2 (generator (4 , tt)))))
      axis8′7-2 = step (sq 7 (sq 2 (generator (4 , tt)))) (P.sum (P.square 13 (P.square 3 (P.square 1 (P.generator (0 , tt))))) (P.square 15 (P.square 2 (P.generator (0 , tt)))))
        ((KappaTopSection.choose (13 ∷ 3 ∷ 1 ∷ [])) ⊕ (KappaTopSection.choose (15 ∷ 2 ∷ []))) E.zero-term
        (first (sq 7 (sq 2 (generator (4 , tt)))) (P.sum (P.square 13 (P.square 3 (P.square 1 (P.generator (0 , tt))))) (P.square 15 (P.square 2 (P.generator (0 , tt))))) (P.At.equal (K 18) (P.square 7 (P.square 2 e₈)) (P.sum (P.square 13 (P.square 3 (P.square 1 (P.generator (0 , tt))))) (P.square 15 (P.square 2 (P.generator (0 , tt))))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
        (add S.on13-3-1 S.on15-2) (λ { (0 , _) → refl ; (1 , _) → refl ; (2 , _) → refl ; (3 , _) → refl ; (4 , _) → refl ; (suc (suc (suc (suc (suc (_))))) , ()) })
        refl
      axis8′8-1 : Good (V (sq 8 (sq 1 (generator (4 , tt)))))
      axis8′8-1 = step (sq 8 (sq 1 (generator (4 , tt)))) (P.sum (P.square 13 (P.square 4 (P.generator (0 , tt)))) (P.sum (P.square 15 (P.square 2 (P.generator (0 , tt)))) (P.sum (P.square 16 (P.square 1 (P.generator (0 , tt)))) (P.square 17 (P.generator (0 , tt))))))
        ((KappaTopSection.choose (13 ∷ 4 ∷ [])) ⊕ ((KappaTopSection.choose (15 ∷ 2 ∷ [])) ⊕ ((KappaTopSection.choose (16 ∷ 1 ∷ [])) ⊕ (KappaTopSection.choose (17 ∷ []))))) ((sq 8 S₉) ⊕ (sq 15 S₂))
        (first (sq 8 (sq 1 (generator (4 , tt)))) (P.sum (P.square 13 (P.square 4 (P.generator (0 , tt)))) (P.sum (P.square 15 (P.square 2 (P.generator (0 , tt)))) (P.sum (P.square 16 (P.square 1 (P.generator (0 , tt)))) (P.square 17 (P.generator (0 , tt)))))) (P.At.equal (K 18) (P.square 8 (P.square 1 e₈)) (P.sum (P.square 13 (P.square 4 (P.generator (0 , tt)))) (P.sum (P.square 15 (P.square 2 (P.generator (0 , tt)))) (P.sum (P.square 16 (P.square 1 (P.generator (0 , tt)))) (P.square 17 (P.generator (0 , tt)))))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
        (add S.on13-4 (add S.on15-2 (add S.on16-1 S.on17))) (λ { (0 , _) → refl ; (1 , _) → refl ; (2 , _) → refl ; (3 , _) → refl ; (4 , _) → refl ; (suc (suc (suc (suc (suc (_))))) , ()) })
        (zero (after 27 8 (van (5 , tt))) (after 20 15 (van (0 , tt))))
      axis8′9 : Good (V (sq 9 (generator (4 , tt))))
      axis8′9 = step (sq 9 (generator (4 , tt))) (P.sum (P.square 13 (P.square 4 (P.generator (0 , tt)))) (P.square 15 (P.square 2 (P.generator (0 , tt)))))
        ((KappaTopSection.choose (13 ∷ 4 ∷ [])) ⊕ (KappaTopSection.choose (15 ∷ 2 ∷ []))) ((sq 4 (sq 2 S₁₁)) ⊕ ((sq 8 S₉) ⊕ ((sq 6 (sq 2 S₉)) ⊕ ((sq 10 (sq 2 S₅)) ⊕ ((sq 9 (sq 3 S₅)) ⊕ ((sq 8 (sq 4 S₅)) ⊕ ((sq 11 (sq 2 S₄)) ⊕ ((sq 9 (sq 4 S₄)) ⊕ (sq 15 S₂)))))))))
        (first (sq 9 (generator (4 , tt))) (P.sum (P.square 13 (P.square 4 (P.generator (0 , tt)))) (P.square 15 (P.square 2 (P.generator (0 , tt))))) (P.At.equal (K 18) (P.square 9 e₈) (P.sum (P.square 13 (P.square 4 (P.generator (0 , tt)))) (P.square 15 (P.square 2 (P.generator (0 , tt))))) (λ { (0 , _) → refl ; (suc (_) , ()) }) fund))
        (add S.on13-4 S.on15-2) (λ { (0 , _) → refl ; (1 , _) → refl ; (2 , _) → refl ; (3 , _) → refl ; (4 , _) → refl ; (suc (suc (suc (suc (suc (_))))) , ()) })
        (zero (after 31 4 (after 29 2 (van (7 , tt)))) (zero (after 27 8 (van (5 , tt))) (zero (after 29 6 (after 27 2 (van (5 , tt)))) (zero (after 25 10 (after 23 2 (van (2 , tt)))) (zero (after 26 9 (after 23 3 (van (2 , tt)))) (zero (after 27 8 (after 23 4 (van (2 , tt)))) (zero (after 24 11 (after 22 2 (van (1 , tt)))) (zero (after 26 9 (after 22 4 (van (1 , tt)))) (after 20 15 (van (0 , tt)))))))))))
      axis8 : (f : Z →∙ K 26) → ST.∣ f ∣₂ ≡ z (4 , tt) →
        (x : H 35 (K 26)) → Good (coHomFun∙ 35 f x)
      axis8 f p = Span.along 25 9 (16 , refl) f (z (4 , tt)) p Good prop base closed
        ( tested Good _ axis8′6-2-1
        , tested Good _ axis8′6-3
        , tested Good _ axis8′7-2
        , tested Good _ axis8′8-1
        , tested Good _ axis8′9
        , tt )

  module On (f : Z →∙ KappaAxes.Y) (mark : (i : Fin 5) →
    ST.∣ KappaAxes.coordinate i ∘∙ f ∣₂ ≡ z i) where
    private
      column : (i : Fin 5) (x : H 35 (K (e i))) →
        Good (coHomFun∙ 35 (KappaAxes.coordinate i ∘∙ f) x)
      column i@(0 , _) = axis1 _ (mark i)
      column i@(1 , _) = axis3 _ (mark i)
      column i@(2 , _) = axis4 _ (mark i)
      column i@(3 , _) = axis6 _ (mark i)
      column i@(4 , _) = axis8 _ (mark i)
      column (suc (suc (suc (suc (suc _)))) , ())
    abstract
      splits : (x : H 35 KappaAxes.Y) → Good (coHomFun∙ 35 f x)
      splits = KappaAxes.span (λ t → Good (coHomFun∙ 35 f t))
        (λ {x} {y} p q → subst Good (sym (pres· (snd (coHomHom∙ 35 f)) x y)) (closed p q))
        (λ i t → subst Good (sym (Exact.Functor.compose ℤ/2 35 f (KappaAxes.coordinate i) t)) (column i t))
