{-# OPTIONS --safe --cubical --guardedness #-}
module SpherePolarAntipode where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (pt)
open import Cubical.Foundations.Path using (compPath→Square)
open import Cubical.Foundations.GroupoidLaws using (rCancel)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Bool using (true; false; not)
open import Cubical.HITs.Sn using (S₊; S₊∙; invSphere; invSphere'; invSphere'≡;
                                   invSphere²; σSn; σ-invSphere)
open import Cubical.HITs.Susp using (north; south; merid; invSusp; suspFun; suspFunIdFun;
                                     SuspBool; S¹→SuspBool; SuspBool→S¹; S¹→SuspBool→S¹)

private
  circle-turn : SuspBool → SuspBool
  circle-turn x = invSusp (suspFun not x)

  half-rotation : (x : SuspBool) → x ≡ circle-turn x
  half-rotation north = merid true
  half-rotation south = sym (merid false)
  half-rotation (merid true i) j =
    compPath→Square {p = merid true} {q = sym (merid false)}
      {r = merid true} {s = sym (merid false)} refl i j
  half-rotation (merid false i) j =
    compPath→Square {p = merid false} {q = sym (merid true)}
      {r = merid true} {s = sym (merid false)}
      (rCancel (merid false) ∙ sym (rCancel (merid true))) i j

-- Negate the polar coordinate and the equatorial direction at every stage.
-- The library uses the circle HIT at dimension one; its usual
-- two-meridian suspension presentation supplies the starting antipode.
polar-antipode : (n : ℕ) → S₊ (suc n) → S₊ (suc n)
polar-antipode zero x = SuspBool→S¹ (circle-turn (S¹→SuspBool x))
polar-antipode (suc n) x = invSusp (suspFun (polar-antipode n) x)

private
  turn₁ : (x : S₊ 1) → polar-antipode 0 x ≡ x
  turn₁ x = cong SuspBool→S¹ (sym (half-rotation (S¹→SuspBool x))) ∙ S¹→SuspBool→S¹ x

  move-reflection : (n : ℕ) (x : S₊ (suc (suc n))) →
    suspFun (invSphere {n = suc n}) x ≡ invSphere x
  move-reflection n x = first x ∙ second x ∙ invSphere'≡ x
    where
    normal : S₊ (suc (suc n)) → S₊ (suc (suc n))
    normal north = north
    normal south = north
    normal (merid v i) = σSn (suc n) (invSphere v) i

    first : (y : S₊ (suc (suc n))) → suspFun (invSphere {n = suc n}) y ≡ normal y
    first north t = north
    first south t = merid (pt (S₊∙ (suc n))) (~ t)
    first (merid v i) t =
      compPath-filler (merid (invSphere v)) (sym (merid (pt (S₊∙ (suc n))))) t i

    second : (y : S₊ (suc (suc n))) → normal y ≡ invSphere' y
    second north t = north
    second south t = north
    second (merid v i) t = σ-invSphere n v t i

  odd→even : (n : ℕ) → ((x : S₊ (suc n)) → polar-antipode n x ≡ x)
    → (x : S₊ (suc (suc n))) → polar-antipode (suc n) x ≡ invSphere x
  odd→even n h x = cong invSusp
    ((λ i → suspFun (λ y → h y i) x) ∙ funExt⁻ suspFunIdFun x)

  even→odd : (n : ℕ) → ((x : S₊ (suc n)) → polar-antipode n x ≡ invSphere x)
    → (x : S₊ (suc (suc n))) → polar-antipode (suc n) x ≡ x
  even→odd n h x = cong invSusp
    ((λ i → suspFun (λ y → h y i) x) ∙ move-reflection n x) ∙ invSphere² (suc (suc n)) x

antipode₄-is-reflection : (x : S₊ 4) → polar-antipode 3 x ≡ invSphere x
antipode₄-is-reflection = odd→even 2 (even→odd 1 (odd→even 0 turn₁))

antipode₅-is-id : (x : S₊ 5) → polar-antipode 4 x ≡ x
antipode₅-is-id = even→odd 3 antipode₄-is-reflection

antipode₆-is-reflection : (x : S₊ 6) → polar-antipode 5 x ≡ invSphere x
antipode₆-is-reflection = odd→even 4 antipode₅-is-id
