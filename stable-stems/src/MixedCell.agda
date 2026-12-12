{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MixedCell where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀; typ; pt)
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath)
open import Cubical.Foundations.Equiv using (_≃_; invEq; retEq)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.HITs.Sn.Base using (S₊; ptSn)
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_)
import FourSphereInputs

private
  module Move (A B : Pointed₀) (p : A ≡ B) where
    abstract
      e : typ A ≃ typ B
      e = pathToEquiv (cong typ p)
      point : fst e (pt A) ≡ pt B
      point = fromPathP (λ i → pt (p i))

      reflect : (x : typ A) → fst e x ≡ pt B → x ≡ pt A
      reflect x q = sym (retEq e x) ∙ cong (invEq e) (q ∙ sym point) ∙ retEq e (pt A)

module At (X : Pointed₀) (z : typ (Ω X)) (r : z ≡ refl) (w : z ≡ z) (s : w ≡ refl) where
  Values = Path (w ≡ w) refl refl

  private
    Y : Pointed₀
    Y = (z ≡ z) , w
    B : Pointed₀
    B = (Ω^ 4) X
    change : Y ≡ (Ω^ 2) X
    change = (λ i → (z ≡ z) , s i) ∙ (λ i → Ω (typ (Ω X) , r i))
    module R = Move ((Ω^ 2) Y) B (cong (Ω^ 2) change)
    shift : {v : Values} → v ≡ refl → fst R.e v ≡ pt B
    shift p = cong (fst R.e) p ∙ R.point

  module From (f : S₊ 3 → S₊ 3 → S₊ 3 → S₊ 3 → Values)
    (first : (b c d : S₊ 3) → f (ptSn 3) b c d ≡ refl)
    (second : (a c d : S₊ 3) → f a (ptSn 3) c d ≡ refl)
    (third : (a b d : S₊ 3) → f a b (ptSn 3) d ≡ refl)
    (fourth : (a b c : S₊ 3) → f a b c (ptSn 3) ≡ refl) where

    private
      module F = FourSphereInputs.Four B (isHomogeneousPath _ _)
        (λ a b c d → fst R.e (f a b c d))
        (λ b c d → shift (first b c d)) (λ a c d → shift (second a c d))
        (λ a b d → shift (third a b d)) (λ a b c → shift (fourth a b c))

    Null : Type₀
    Null = (a b c d : S₊ 3) → f a b c d ≡ refl

    abstract
      cell : typ ((Ω^ 16) X)
      cell = F.value

      evaluate : Null → cell ≡ refl
      evaluate h = F.evaluate (λ a b c d → shift (h a b c d))

      reconstruct : cell ≡ refl → Null
      reconstruct p a b c d = R.reflect (f a b c d) (F.reconstruct p a b c d)
