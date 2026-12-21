{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimLines where

-- The degree-two relation on the second axis moves both factors
-- into the image of the three-sphere under the looped inclusion.

open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Data.Int.Base using (pos; abs)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Sigma using (_×_; map-×)
open import Cubical.HITs.Sn.Degree using (degree)
open import Cubical.HITs.Susp using (toSuspPointed)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→pres∙)
open import Cubical.Foundations.Path using (compPathr-cancel)
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import JamesLowDimension using (section-connectivity)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
import QuaternionicAxes as A
import QuaternionicRim as R
import FreeScalar
open A using (X; Y; B; b; u; d; unit; other; π₁; π₂)

T₀ = S₊ 3 × S₊ 6
axes : T₀ → typ X
axes (x , y) = fst other y ∙ fst unit x

abstract
  connected : isConnectedFun 10 axes
  connected = isConnectedComp A.Split.map (map-× (idfun _) (fst (toSuspPointed (S₊∙ 6)))) 10
    (isEquiv→isConnected _ A.Split.equiv 10) (isConnected-map-× 10 _
      (isConnectedFunSubtr 10 2 _ (isConnectedσ 5 {A = S₊∙ 6} (sphereConnected 6))))

private
  two-lines : S₊ 3 × S₊ 3 → typ X
  two-lines (x , y) = sym (fst unit y) ∙ fst unit x

  abstract
    lift : T.∥ Σ[ g ∈ (S₊ 3 × S₊ 3 → typ B) ] ((z : S₊ 3 × S₊ 3) → fst u (g z) ≡ two-lines z) ∥₁
    lift = T.map (λ h → (λ { (x , y) → fst (h x y) }) , (λ { (x , y) → snd (h x y) }))
      (Dim.sphere 3 (λ x → (y : S₊ 3) → fiber (fst u) (two-lines (x , y)))
        (λ x → section-connectivity 3 (Dim.sphere 3) 4 (λ y → fiber (fst u) (two-lines (x , y))) (λ y →
          isConnectedFunSubtr 7 2 _ A.u-connected (two-lines (x , y)))))

    cancel : {U V : Pointed₀} (f : typ (Ω U) → typ (Ω V))
      (pres : (p q : typ (Ω U)) → f (p ∙ q) ≡ f p ∙ f q) →
      (p q : typ (Ω U)) → f (p ∙ q) ≡ refl → f p ≡ f (sym q)
    cancel f pres p q t = cong f (sym (compPathr-cancel (sym q) p))
      ∙ pres (p ∙ q) (sym q) ∙ cong (_∙ f (sym q)) t ∙ sym (lUnit (f (sym q)))

    translate : {U V : Pointed₀} (f : typ (Ω U) → typ (Ω V))
      (pres : (p q : typ (Ω U)) → f (p ∙ q) ≡ f p ∙ f q) →
      (p q r s : typ (Ω U)) → f p ≡ f q → s ≡ q ∙ r → f (p ∙ r) ≡ f s
    translate f pres p q r s t e = pres p r ∙ cong (_∙ f r) t ∙ sym (pres q r) ∙ cong f (sym e)

module Using {P : Type₀} (prop : isProp P)
    (build : (ρ : S₊ 6 → S₊ 6) → degree 6 ρ ≡ pos 2 →
      (low : S₊ 6 → S₊ 3) (mixed : T₀ → typ B) →
      ((y : S₊ 6) → fst b (fst other (ρ y)) ≡ fst b (sym (fst unit (low y)))) →
      ((x : S₊ 3) (y : S₊ 6) → fst b (axes (x , ρ y)) ≡ fst d (mixed (x , y))) → P) where
  private
    module At (v : R.Lift) (a : S₊ 6 → S₊ 6)
        (deg : fst (π₂ ∘∙ fst v) ∘ a ≡ FreeScalar.pinch 5 2)
        (g : S₊ 3 × S₊ 3 → typ B) (t : (z : S₊ 3 × S₊ 3) → fst u (g z) ≡ two-lines z) where
      l = fst (π₁ ∘∙ fst v) ∘ a
      r = fst (π₂ ∘∙ fst v) ∘ a
      abstract
        right₀ : (y : S₊ 6) → fst b (fst other (r y)) ≡ fst b (sym (fst unit (l y)))
        right₀ y = cancel {S₊∙ 4} {A.M.stage} (fst b) (Ω→pres∙ A.M.bottom) (fst other (r y))
          (fst unit (l y)) (λ i → fst (R.At.null v i) (a y))

        reduction : P
        reduction = build r (cong (degree 6) deg ∙ FreeScalar.value 5 2) l
          (λ z → g (fst z , l (snd z))) right₀
          (λ x y → translate {S₊∙ 4} {A.M.stage} (fst b) (Ω→pres∙ A.M.bottom)
            (fst other (r y)) (sym (fst unit (l y))) (fst unit x) (fst u (g (x , l y))) (right₀ y) (t (x , l y)))

  abstract
    apply : ((v : R.Lift) → abs (degree 6 (fst (π₂ ∘∙ fst v))) ≡ 2) → P
    apply two = T.rec prop (λ v → T.rec prop (λ { (a , p) →
      T.rec prop (λ { (g , t) → At.reduction v a p g t }) lift })
      (FreeScalar.adjust 5 2 (fst (π₂ ∘∙ fst v)) (FreeScalar.pinch 5 2) (two v) (FreeScalar.value 5 2))) R.exists
