{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module ThirdMixedDegreeThree where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (isSetℕ; zero; suc)
open import Cubical.Data.Int using (ℤ; pos; negsuc; abs; abs→⊎; -_; _+_)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.HITs.Sn using (S₊; S₊∙)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.ZCohomology.GroupStructure using (_+ₕ_)
open import SixRimCalibration using (SameSign; sign-map)
import JamesRimPrimaryLift as J
import RelativeMixedCup as M
import RelativeMixedDegree as D
import RelativeBottomCollapse as R
import ThirdMixedCupBoundary as B
import ThirdMixedCubicEvaluation as T
import JamesCubicDiskUnit as Cubic
import JamesCubicConeUnit as Cone
import ThirdConeCohomology as Q
import JamesRimFiniteStage as Fin
open import Cubical.ZCohomology.Base using (coHomK)

private
  magnitude : (x : ℤ) → abs (- x) ≡ abs x
  magnitude (pos zero) = refl
  magnitude (pos (suc n)) = refl
  magnitude (negsuc n) = refl

  equal-magnitudes : {x y : ℤ} → SameSign ℤGroup x y → abs y ≡ abs x
  equal-magnitudes (inl p) = cong abs (sym p)
  equal-magnitudes {y = y} (inr p) = sym (magnitude y) ∙ cong abs (sym p)

  triple-unit : (x : ℤ) → abs x ≡ 1 → abs (x + (x + x)) ≡ 3
  triple-unit x p with abs→⊎ x 1 p
  ... | inl q = cong (λ z → abs (z + (z + z))) q
  ... | inr q = cong (λ z → abs (z + (z + z))) q

-- The orientation of either sphere is immaterial to this degree.
calibrated-degree-three : T.QuadraticCalibration → (f : S₊∙ 5 →∙ J.Q.fib)
  (over : (s : S₊ 5) → fst (fst f s) ≡ B.α s)
  (h : M.Trivialization) (ext : M.Extension h) →
  abs (fst (D.pairing (fst ext)) (fst (R.L.A→B 4) ST.∣ f ∣₂)) ≡ 3
calibrated-degree-three calibrated f over h ext = PT.rec (isSetℕ _ _) choose Cubic.descended-cubic
  where
  choose : (Σ[ d ∈ (Q.Top → coHomK 6) ] ((w : typ Fin.three) → d (Q.embed w) ≡ Cubic.γ w)) →
    abs (fst (D.pairing (fst ext)) (fst (R.L.A→B 4) ST.∣ f ∣₂)) ≡ 3
  choose (d , desc) = equal-magnitudes (sign-map D.H⁶-degree (E.triple-evaluation calibrated))
    ∙ cong abs split ∙ triple-unit _ (Cone.cone-unit d desc)
    where
    module E = T.Evaluate f over h ext d desc
    a = E.disk-class
    value = fst D.H⁶-degree
    split : value (a +ₕ (a +ₕ a)) ≡ value a + (value a + value a)
    split = IsGroupHom.pres· (snd D.H⁶-degree) a (a +ₕ a)
      ∙ cong (value a +_) (IsGroupHom.pres· (snd D.H⁶-degree) a a)
