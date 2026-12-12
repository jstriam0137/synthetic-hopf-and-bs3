{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TransferDegree where

-- The fourfold suspension is enough in the three-primary range.
-- Compare the two target charts via a sphere automorphism.
open import Cubical.Foundations.Prelude hiding (comp; lift)
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; zero; suc; _·_; ·-identityˡ; snotz; injSuc; 0≡m·0)
open import Cubical.Data.Int using (abs; abs·)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Susp using (Susp; Susp∙)
open import Cubical.HITs.Sn.Degree using (degree; degreeComp; degreeIdfun; degreeSusp)
open import LineRead using (raw)
open import StemSeven.JamesJoin using (Suspⁿ; up)
open import CrossPower using (Loops; induced)
open import JoinPower using (weight; up-equiv; comp; on-test; read)

private
  variable X Y B D : Type₀

  unit : (a b : ℕ) → a · b ≡ 1 → b ≡ 1
  unit zero _ p = Empty.rec (snotz (sym p))
  unit (suc m) zero p = Empty.rec (snotz (sym p ∙ sym (0≡m·0 (suc m))))
  unit (suc m) (suc zero) _ = refl
  unit (suc m) (suc (suc n)) p = Empty.rec (snotz (injSuc p))

  abstract
    sign : (e : S₊ 11 ≃ S₊ 11) → weight 11 (fst e) ≡ 1
    sign e = unit (weight 11 (invEq e)) (weight 11 (fst e))
      (sym (abs· (degree 11 (invEq e)) (degree 11 (fst e))) ∙ cong abs
        (sym (degreeComp 11 (invEq e) (fst e))
          ∙ cong (degree 11) (funExt (retEq e)) ∙ degreeIdfun 11))

    change : (a b : Y ≃ S₊ 11) (f : S₊ 11 → Y) →
      weight 11 (fst a ∘ f) ≡ weight 11 (fst b ∘ f)
    change a b f = let e = compEquiv (invEquiv b) a in
      cong (weight 11) (funExt λ x → cong (fst a) (sym (retEq b (f x))))
      ∙ cong abs (degreeComp 11 (fst e) (fst b ∘ f))
      ∙ abs· (degree 11 (fst e)) (degree 11 (fst b ∘ f))
      ∙ cong (_· weight 11 (fst b ∘ f)) (sign e) ∙ ·-identityˡ _

    stable : (f : S₊ 9 → S₊ 9) → weight 11 (up 2 f) ≡ weight 9 f
    stable f = cong abs (sym (degreeSusp 9 f ∙ degreeSusp 10 (up 1 f)))

lift : (Susp X → Loops Y) → Suspⁿ 4 X → Suspⁿ 4 Y
lift {Y = Y} v = up 2 (raw (Susp∙ (Susp Y)) v)

module At {D X Y B : Type₀} (a : D ≃ Suspⁿ 4 X) (b : Suspⁿ 4 Y ≃ B) (p : S₊ 7 → X) where
  θ : (Susp X → Loops Y) → D → B
  θ v = fst b ∘ lift v ∘ fst a
  r : S₊ 11 → D
  r = invEq a ∘ up 4 p

  abstract
    scale : (n : ℕ) (f : X → Y) (q : Y ≃ S₊ 7) →
      weight 7 (fst q ∘ f ∘ p) ≡ 2 →
      (v : Susp X → Loops Y) → v ≡ induced n f → (c : B ≃ S₊ 11) →
      weight 11 (fst c ∘ θ v ∘ r) ≡ 2 · n
    scale n f q h v e c = let
      g = raw (Susp∙ (Susp Y)) (induced n f)
      t = fst q ∘ f ∘ p
      in cong (weight 11) (cong (λ w → fst c ∘ θ w ∘ r) e ∙
          funExt λ x → cong (fst c ∘ fst b ∘ up 2 g) (secEq a (up 4 p x)))
        ∙ change (compEquiv b c) (up-equiv 4 q) (up 2 g ∘ up 4 p)
        ∙ cong (weight 11) (cong (up 4 (fst q) ∘_) (comp 2 g (up 2 p))
          ∙ comp 2 (up 2 (fst q)) (g ∘ up 2 p)
          ∙ cong (up 2) (on-test n f p (fst q)))
        ∙ stable (raw (S₊∙ 9) (induced n t)) ∙ read n t h
