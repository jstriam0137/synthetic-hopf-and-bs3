{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=120 #-}
module LineFiveProduct where

-- The degree contributed by the four copies of the CP³ family
-- is 1344⁴, congruent to 1 modulo five. Work with residues at
-- each multiplication, never expanding the full integer.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Foundations.Pointed using (pt)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ; _·_; ·-comm; ·-assoc; snotz)
open import Cubical.Data.Nat.Mod using (_mod_; mod·mod≡mod)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Int using (ℤ; pos; abs; abs·) renaming (_·_ to _*_)
open import Cubical.HITs.Sn.Degree using (degree; degreeComp)
import Cubical.HITs.PropositionalTruncation as PT
open import StemSeven.ProjectiveFour using (Result)
open import StemSeven.ProjectiveExtension using (module CP)
open import LineCP3 using (module Build)
open import LineAxes using (Comparison; quad-chart; module Assemble)
open import LineSuspensions using (circle-chart)
open import StableLine using (Reject; obstruction)
import JoinFourDegree as Four

private
  fourth : ℤ → ℤ
  fourth a = ((a * a) * a) * a

  abstract
    mod-prod : (x y m n : ℕ) → x mod 5 ≡ m → y mod 5 ≡ n →
      (x · y) mod 5 ≡ (m · n) mod 5
    mod-prod x y m n p q = mod·mod≡mod 5 x y ∙ cong₂ (λ r s → (r · s) mod 5) p q

    mod-abs : (x y : ℤ) (m n : ℕ) → abs x mod 5 ≡ m → abs y mod 5 ≡ n →
      abs (x * y) mod 5 ≡ (m · n) mod 5
    mod-abs x y m n p q = cong (_mod 5) (abs· x y) ∙ mod-prod (abs x) (abs y) m n p q

    unit : (a : ℤ) → a ≡ pos 1344 → abs (fourth a) mod 5 ≡ 1
    unit a p = let u = cong (λ j → abs j mod 5) p in
      mod-abs ((a * a) * a) a 4 4
        (mod-abs (a * a) a 1 4 (mod-abs a a 4 4 u u) u) u

    swap : (k m n : ℕ) → k · (m · n) ≡ m · (k · n)
    swap k m n = ·-assoc k m n ∙ cong (_· n) (·-comm k m) ∙ sym (·-assoc m k n)

    reject : (k m n t : ℕ) → k · n ≡ 1536 → m mod 5 ≡ 1 → t ≡ m · n →
      (3 · t) mod 5 ≡ 0 → ⊥
    reject k m n t q u p z = snotz (sym high ∙ low)
      where
      low : (k · (3 · t)) mod 5 ≡ 0
      low = mod-prod k (3 · t) (k mod 5) 0 refl z ∙ cong (_mod 5) (·-comm (k mod 5) 0)
      high : (k · (3 · t)) mod 5 ≡ 3
      high = cong (_mod 5) (swap k 3 t ∙ cong (3 ·_)
        (cong (k ·_) p ∙ swap k m n ∙ cong (m ·_) q))
        ∙ mod-prod 3 (m · 1536) 3 1 refl (mod-prod m 1536 1 1 u refl)

module On (w : Result) (C : Comparison) where
  private
    module V = Build w
    module A = Assemble V.φ C
    f = Four.quad A.h
    a = degree 3 A.h

    abstract
      value : abs (degree 15 A.g) ≡ abs (fourth a) · abs (degree 15 A.d)
      value = cong abs (cong (degree 15) A.compare
        ∙ degreeComp 15 (fst Four.chart ∘ f ∘ invEq Four.chart) A.d
        ∙ cong (_* degree 15 A.d) (Four.fourth A.h))
        ∙ abs· (fourth a) (degree 15 A.d)

      divide : Reject → (3 · abs (degree 15 A.g)) mod 5 ≡ 0
      divide r = PT.rec (Cubical.Data.Nat.isSetℕ _ _)
        (λ { (F , q) → obstruction r F 3 A.g (λ x → funExt⁻ q (invEq circle-chart x)) })
        A.complete

  abstract
    impossible : Reject → (k : ℕ) →
      k · abs (degree 15 (fst quad-chart ∘ C (pt (CP.HP∙ 4)) ∘ invEq circle-chart)) ≡ 1536 → ⊥
    impossible r k q = reject k (abs (fourth a)) (abs (degree 15 A.d)) (abs (degree 15 A.g))
      q (unit a V.value) value (divide r)
