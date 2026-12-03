{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.Degree32ProjectiveProbeTable where

-- Coefficient probes from projective products of at most three factors.
-- Arithmetic certificates for the twelve named square words; realization
-- of the coefficient functionals on cohomology is a separate theorem.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool; true; false; _and_; _⊕_; if_then_else_)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _∸_; _≡ᵇ_; _<ᵇ_)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Sigma using (_×_)
open import HopfInvariantOne.Algebra.BooleanReflection using (lucas6)
open import HopfInvariantOne.Geometry.Degree16TwelveWordRead using (Index; w9-4-2-1; w10-4-2; w10-5-1; w11-4-1; w11-5; w12-3-1; w12-4; w13-2-1; w13-3; w14-2; w15-1; w16)

Exponents = ℕ × ℕ × ℕ
Probe = Exponents × Exponents
-- Operations are listed in order of application.
schedule : Index → List ℕ
schedule w9-4-2-1 = 1 ∷ 2 ∷ 4 ∷ 9 ∷ []
schedule w10-4-2 = 2 ∷ 4 ∷ 10 ∷ []
schedule w10-5-1 = 1 ∷ 5 ∷ 10 ∷ []
schedule w11-4-1 = 1 ∷ 4 ∷ 11 ∷ []
schedule w11-5 = 5 ∷ 11 ∷ []
schedule w12-3-1 = 1 ∷ 3 ∷ 12 ∷ []
schedule w12-4 = 4 ∷ 12 ∷ []
schedule w13-2-1 = 1 ∷ 2 ∷ 13 ∷ []
schedule w13-3 = 3 ∷ 13 ∷ []
schedule w14-2 = 2 ∷ 14 ∷ []
schedule w15-1 = 1 ∷ 15 ∷ []
schedule w16 = 16 ∷ []

probe : Index → Probe
probe w9-4-2-1 = (16 , 0 , 0) , (32 , 0 , 0)
probe w10-4-2 = (1 , 15 , 0) , (2 , 30 , 0)
probe w10-5-1 = (1 , 15 , 0) , (4 , 28 , 0)
probe w11-4-1 = (1 , 15 , 0) , (8 , 24 , 0)
probe w11-5 = (2 , 14 , 0) , (4 , 28 , 0)
probe w12-3-1 = (2 , 14 , 0) , (8 , 24 , 0)
probe w12-4 = (3 , 13 , 0) , (6 , 26 , 0)
probe w13-2-1 = (3 , 13 , 0) , (8 , 24 , 0)
probe w13-3 = (4 , 12 , 0) , (8 , 24 , 0)
probe w14-2 = (5 , 11 , 0) , (10 , 22 , 0)
probe w15-1 = (2 , 3 , 11) , (2 , 6 , 24)
probe w16 = (2 , 7 , 7) , (2 , 10 , 20)

private
  total : ℕ → (ℕ → Bool) → Bool
  total zero f = f 0
  total (suc n) f = f (suc n) ⊕ total n f

  same : Exponents → Exponents → Bool
  same (a , b , c) (x , y , z) = (a ≡ᵇ x) and ((b ≡ᵇ y) and (c ≡ᵇ z))
  admissible-step : ℕ → ℕ → ℕ → Bool
  admissible-step n k target = ((n + k) <ᵇ suc target) and lucas6 n k

  run : List ℕ → Exponents → Exponents → Bool
  run [] src dst = same src dst
  run (n ∷ ns) (a , b , c) (x , y , z) = total n λ j →
    if admissible-step a j x then total (n ∸ j) (λ k →
        let l = n ∸ (j + k) in
        (admissible-step b k y and admissible-step c l z) and
          run ns ((a + j) , (b + k) , (c + l)) (x , y , z))
      else false

-- Public recurrence used to compare the computed coefficients with the geometric evaluation.
probe-sum = total
match-exponents = same
allowed-step = admissible-step
coefficient = run

entry : Index → Index → Bool
entry row word = run (schedule word) (probe row .fst) (probe row .snd)

-- Inverse row operations, selected once over F₂. Each equation below
-- is verified against the computed Cartan/binomial coefficients.
rows : Index → List Index
rows w9-4-2-1 = w9-4-2-1 ∷ w10-4-2 ∷ w10-5-1 ∷ w11-4-1 ∷ []
rows w10-4-2 = w9-4-2-1 ∷ w11-5 ∷ w12-3-1 ∷ []
rows w10-5-1 = w10-5-1 ∷ w11-5 ∷ w12-3-1 ∷ w12-4 ∷ w13-2-1 ∷ []
rows w11-4-1 = w9-4-2-1 ∷ w10-4-2 ∷ w10-5-1 ∷ w11-4-1 ∷ w12-3-1 ∷ w13-3 ∷ w14-2 ∷ w15-1 ∷ []
rows w11-5 = w11-5 ∷ w12-4 ∷ w15-1 ∷ []
rows w12-3-1 = w9-4-2-1 ∷ w10-5-1 ∷ w11-5 ∷ w12-4 ∷ w13-3 ∷ []
rows w12-4 = w9-4-2-1 ∷ w13-3 ∷ []
rows w13-2-1 = w9-4-2-1 ∷ w10-4-2 ∷ w10-5-1 ∷ []
rows w13-3 = w11-5 ∷ w12-3-1 ∷ w13-3 ∷ w16 ∷ []
rows w14-2 = w9-4-2-1 ∷ w11-5 ∷ []
rows w15-1 = w9-4-2-1 ∷ w10-4-2 ∷ []
rows w16 = w9-4-2-1 ∷ []

sum : List Index → (Index → Bool) → Bool
sum [] v = false
sum (r ∷ rs) v = v r ⊕ sum rs v
recover : Index → (Index → Bool) → Bool
recover w = sum (rows w)

indicator : Index → Index → Bool
indicator w9-4-2-1 w9-4-2-1 = true
indicator w10-4-2 w10-4-2 = true
indicator w10-5-1 w10-5-1 = true
indicator w11-4-1 w11-4-1 = true
indicator w11-5 w11-5 = true
indicator w12-3-1 w12-3-1 = true
indicator w12-4 w12-4 = true
indicator w13-2-1 w13-2-1 = true
indicator w13-3 w13-3 = true
indicator w14-2 w14-2 = true
indicator w15-1 w15-1 = true
indicator w16 w16 = true
indicator _ _ = false

separates : (a word : Index) → recover a (λ row → entry row word) ≡ indicator a word
separates w9-4-2-1 w9-4-2-1 = refl
separates w9-4-2-1 w10-4-2 = refl
separates w9-4-2-1 w10-5-1 = refl
separates w9-4-2-1 w11-4-1 = refl
separates w9-4-2-1 w11-5 = refl
separates w9-4-2-1 w12-3-1 = refl
separates w9-4-2-1 w12-4 = refl
separates w9-4-2-1 w13-2-1 = refl
separates w9-4-2-1 w13-3 = refl
separates w9-4-2-1 w14-2 = refl
separates w9-4-2-1 w15-1 = refl
separates w9-4-2-1 w16 = refl
separates w10-4-2 w9-4-2-1 = refl
separates w10-4-2 w10-4-2 = refl
separates w10-4-2 w10-5-1 = refl
separates w10-4-2 w11-4-1 = refl
separates w10-4-2 w11-5 = refl
separates w10-4-2 w12-3-1 = refl
separates w10-4-2 w12-4 = refl
separates w10-4-2 w13-2-1 = refl
separates w10-4-2 w13-3 = refl
separates w10-4-2 w14-2 = refl
separates w10-4-2 w15-1 = refl
separates w10-4-2 w16 = refl
separates w10-5-1 w9-4-2-1 = refl
separates w10-5-1 w10-4-2 = refl
separates w10-5-1 w10-5-1 = refl
separates w10-5-1 w11-4-1 = refl
separates w10-5-1 w11-5 = refl
separates w10-5-1 w12-3-1 = refl
separates w10-5-1 w12-4 = refl
separates w10-5-1 w13-2-1 = refl
separates w10-5-1 w13-3 = refl
separates w10-5-1 w14-2 = refl
separates w10-5-1 w15-1 = refl
separates w10-5-1 w16 = refl
separates w11-4-1 w9-4-2-1 = refl
separates w11-4-1 w10-4-2 = refl
separates w11-4-1 w10-5-1 = refl
separates w11-4-1 w11-4-1 = refl
separates w11-4-1 w11-5 = refl
separates w11-4-1 w12-3-1 = refl
separates w11-4-1 w12-4 = refl
separates w11-4-1 w13-2-1 = refl
separates w11-4-1 w13-3 = refl
separates w11-4-1 w14-2 = refl
separates w11-4-1 w15-1 = refl
separates w11-4-1 w16 = refl
separates w11-5 w9-4-2-1 = refl
separates w11-5 w10-4-2 = refl
separates w11-5 w10-5-1 = refl
separates w11-5 w11-4-1 = refl
separates w11-5 w11-5 = refl
separates w11-5 w12-3-1 = refl
separates w11-5 w12-4 = refl
separates w11-5 w13-2-1 = refl
separates w11-5 w13-3 = refl
separates w11-5 w14-2 = refl
separates w11-5 w15-1 = refl
separates w11-5 w16 = refl
separates w12-3-1 w9-4-2-1 = refl
separates w12-3-1 w10-4-2 = refl
separates w12-3-1 w10-5-1 = refl
separates w12-3-1 w11-4-1 = refl
separates w12-3-1 w11-5 = refl
separates w12-3-1 w12-3-1 = refl
separates w12-3-1 w12-4 = refl
separates w12-3-1 w13-2-1 = refl
separates w12-3-1 w13-3 = refl
separates w12-3-1 w14-2 = refl
separates w12-3-1 w15-1 = refl
separates w12-3-1 w16 = refl
separates w12-4 w9-4-2-1 = refl
separates w12-4 w10-4-2 = refl
separates w12-4 w10-5-1 = refl
separates w12-4 w11-4-1 = refl
separates w12-4 w11-5 = refl
separates w12-4 w12-3-1 = refl
separates w12-4 w12-4 = refl
separates w12-4 w13-2-1 = refl
separates w12-4 w13-3 = refl
separates w12-4 w14-2 = refl
separates w12-4 w15-1 = refl
separates w12-4 w16 = refl
separates w13-2-1 w9-4-2-1 = refl
separates w13-2-1 w10-4-2 = refl
separates w13-2-1 w10-5-1 = refl
separates w13-2-1 w11-4-1 = refl
separates w13-2-1 w11-5 = refl
separates w13-2-1 w12-3-1 = refl
separates w13-2-1 w12-4 = refl
separates w13-2-1 w13-2-1 = refl
separates w13-2-1 w13-3 = refl
separates w13-2-1 w14-2 = refl
separates w13-2-1 w15-1 = refl
separates w13-2-1 w16 = refl
separates w13-3 w9-4-2-1 = refl
separates w13-3 w10-4-2 = refl
separates w13-3 w10-5-1 = refl
separates w13-3 w11-4-1 = refl
separates w13-3 w11-5 = refl
separates w13-3 w12-3-1 = refl
separates w13-3 w12-4 = refl
separates w13-3 w13-2-1 = refl
separates w13-3 w13-3 = refl
separates w13-3 w14-2 = refl
separates w13-3 w15-1 = refl
separates w13-3 w16 = refl
separates w14-2 w9-4-2-1 = refl
separates w14-2 w10-4-2 = refl
separates w14-2 w10-5-1 = refl
separates w14-2 w11-4-1 = refl
separates w14-2 w11-5 = refl
separates w14-2 w12-3-1 = refl
separates w14-2 w12-4 = refl
separates w14-2 w13-2-1 = refl
separates w14-2 w13-3 = refl
separates w14-2 w14-2 = refl
separates w14-2 w15-1 = refl
separates w14-2 w16 = refl
separates w15-1 w9-4-2-1 = refl
separates w15-1 w10-4-2 = refl
separates w15-1 w10-5-1 = refl
separates w15-1 w11-4-1 = refl
separates w15-1 w11-5 = refl
separates w15-1 w12-3-1 = refl
separates w15-1 w12-4 = refl
separates w15-1 w13-2-1 = refl
separates w15-1 w13-3 = refl
separates w15-1 w14-2 = refl
separates w15-1 w15-1 = refl
separates w15-1 w16 = refl
separates w16 w9-4-2-1 = refl
separates w16 w10-4-2 = refl
separates w16 w10-5-1 = refl
separates w16 w11-4-1 = refl
separates w16 w11-5 = refl
separates w16 w12-3-1 = refl
separates w16 w12-4 = refl
separates w16 w13-2-1 = refl
separates w16 w13-3 = refl
separates w16 w14-2 = refl
separates w16 w15-1 = refl
separates w16 w16 = refl
