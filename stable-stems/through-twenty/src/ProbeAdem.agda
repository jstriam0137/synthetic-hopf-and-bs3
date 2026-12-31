{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeAdem where

-- Identities on a single class, grouped by their use in the comparison.
-- The first argument to each AtClass lemma bounds the number of Adem
-- reductions per word. The next one is the input degree. After the
-- words have been supplied, refl checks the cancellation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Algebra.AbGroup.Base using (AbGroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
open import AdamsTerms using (H; module At)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom)
open import HopfInvariantOne.Algebra.AdmissibleWords using (Word)
open import CohomologyAdem using (word)

-- Adem relations used to lift the fourth row of the probe integrally.
module Front (U : Pointed₀) where
  open CohomologyAdem.On U using (module AtClass)

  abstract
    first : (u : fst (H U 48)) → SqRed⁺ 51 1 (SqRed⁺ 48 3 u) ≡ 0ₕ∙ 52
    first u = AtClass.zero 5 48 u (word (1 ∷ 3 ∷ [])) refl

    third : (u : fst (H U 52)) → SqRed⁺ 54 1 (SqRed⁺ 52 2 u) ≡ SqRed⁺ 52 3 u
    third u = AtClass.same 5 52 u (word (1 ∷ 2 ∷ [])) (word (3 ∷ [])) refl

    fourth : (u : fst (H U 48)) → SqRed⁺ 54 1 (SqRed⁺ 50 4 (SqRed⁺ 48 2 u))
      ≡ SqRed⁺ 51 4 (SqRed⁺ 48 3 u)
    fourth u = AtClass.same 5 48 u (word (1 ∷ 4 ∷ 2 ∷ [])) (word (4 ∷ 3 ∷ [])) refl

-- Adem relations for the two changes carried by the degree-51 class.
module Rotation (U : Pointed₀) where
  open CohomologyAdem.On U using (module AtClass)

  abstract
    closed-at : (d : ℕ) (u : fst (H U d)) →
      SqRed⁺ (d + 1) 1 (SqRed⁺ d 1 u) ≡ 0ₕ∙ ((d + 1) + 1)
    closed-at d u = AtClass.zero 10 d u (word (1 ∷ 1 ∷ [])) refl

    closed : (u : fst (H U 51)) → SqRed⁺ 52 1 (SqRed⁺ 51 1 u) ≡ 0ₕ∙ 53
    closed = closed-at 51

    first-two : (u : fst (H U 51)) →
      SqRed⁺ 54 1 (SqRed⁺ 52 2 (SqRed⁺ 51 1 u)) ≡ SqRed⁺ 52 3 (SqRed⁺ 51 1 u)
    first-two u = AtClass.same 10 51 u (word (1 ∷ 2 ∷ 1 ∷ [])) (word (3 ∷ 1 ∷ [])) refl

    drops : (u : fst (H U 51)) → SqRed⁺ 55 5 (SqRed⁺ 54 1 (SqRed⁺ 52 2 (SqRed⁺ 51 1 u))) ≡ 0ₕ∙ 60
    drops u = AtClass.zero 10 51 u (word (5 ∷ 1 ∷ 2 ∷ 1 ∷ [])) refl

-- Rotating the third nullhomotopy by Sq²x preserves the low readings
-- when Sq¹x vanishes and Sq⁴x = Sq³Sq¹v. The top correction is
-- Sq¹⁰ Sq² x modulo a first square.
module Third (U : Pointed₀) where
  open CohomologyAdem.On U using (module AtClass)

  abstract
    paired : (u : fst (H U 51)) → SqRed⁺ 53 2 (SqRed⁺ 51 2 u) ≡ SqRed⁺ 52 3 (SqRed⁺ 51 1 u)
    paired u = AtClass.same 10 51 u (word (2 ∷ 2 ∷ [])) (word (3 ∷ 1 ∷ [])) refl

    five : (u : fst (H U 51)) → SqRed⁺ 53 7 (SqRed⁺ 51 2 u) ≡ SqRed⁺ 55 5 (SqRed⁺ 51 4 u)
    five u = AtClass.same 10 51 u (word (7 ∷ 2 ∷ [])) (word (5 ∷ 4 ∷ [])) refl

    off-five : (u : fst (H U 51)) → SqRed⁺ 55 5 (SqRed⁺ 52 3 (SqRed⁺ 51 1 u)) ≡ 0ₕ∙ 60
    off-five u = AtClass.zero 10 51 u (word (5 ∷ 3 ∷ 1 ∷ [])) refl

    off-four : (u : fst (H U 51)) → SqRed⁺ 56 4 (SqRed⁺ 55 1 (SqRed⁺ 52 3 (SqRed⁺ 51 1 u))) ≡ 0ₕ∙ 60
    off-four u = AtClass.zero 10 51 u (word (4 ∷ 1 ∷ 3 ∷ 1 ∷ [])) refl

    four : (u : fst (H U 51)) → SqRed⁺ 56 4 (SqRed⁺ 54 2 (SqRed⁺ 53 1 (SqRed⁺ 51 2 u))) ≡ AbGroupStr._+_ (snd (H U 60)) (SqRed⁺ 56 4 (SqRed⁺ 55 1 (SqRed⁺ 51 4 u))) (SqRed⁺ 54 6 (SqRed⁺ 52 2 (SqRed⁺ 51 1 u)))
    four u = AtClass.split 10 51 u
      (word (4 ∷ 2 ∷ 1 ∷ 2 ∷ []))
      (word (4 ∷ 1 ∷ 4 ∷ []))
      (word (6 ∷ 2 ∷ 1 ∷ [])) refl

    seven : (u : fst (H U 51)) → SqRed⁺ 56 7 (SqRed⁺ 54 2 (SqRed⁺ 53 1 (SqRed⁺ 51 2 u))) ≡ SqRed⁺ 62 1 (SqRed⁺ 54 8 (SqRed⁺ 51 3 u))
    seven u = AtClass.same 10 51 u (word (7 ∷ 2 ∷ 1 ∷ 2 ∷ [])) (word (1 ∷ 8 ∷ 3 ∷ [])) refl

  module Given (x v : fst (H U 51)) (a : SqRed⁺ 51 1 x ≡ 0ₕ∙ 52)
    (b : SqRed⁺ 51 4 x ≡ SqRed⁺ 52 3 (SqRed⁺ 51 1 v)) where
    module V = AbGroupStr (snd (H U 60))
    abstract
      two : SqRed⁺ 53 2 (SqRed⁺ 51 2 x) ≡ 0ₕ∙ 55
      two = paired x ∙ cong (SqRed⁺ 52 3) a ∙ IsGroupHom.pres1 (snd (SqRed⁺Hom 52 3))
      second : SqRed⁺ 53 7 (SqRed⁺ 51 2 x) ≡ 0ₕ∙ 60
      second = five x ∙ cong (SqRed⁺ 55 5) b ∙ off-five v
      first : SqRed⁺ 56 4 (SqRed⁺ 54 2 (SqRed⁺ 53 1 (SqRed⁺ 51 2 x))) ≡ 0ₕ∙ 60
      first = four x ∙ cong₂ V._+_
        (cong (λ z → SqRed⁺ 56 4 (SqRed⁺ 55 1 z)) b ∙ off-four v)
        (cong (SqRed⁺ 54 6) (cong (SqRed⁺ 52 2) a ∙ IsGroupHom.pres1 (snd (SqRed⁺Hom 52 2)))
          ∙ IsGroupHom.pres1 (snd (SqRed⁺Hom 54 6))) ∙ V.+IdL _

-- Adem reductions for the ninth-square ambiguity.
module Fifth (U : Pointed₀) where
  open CohomologyAdem.On U using (module AtClass)

  abstract
    axis48 : (u : fst (H U 48)) → SqRed⁺ 63 1 (SqRed⁺ 51 12 (SqRed⁺ 48 3 u)) ≡
      AbGroupStr._+_ (snd (H U 64)) (SqRed⁺ 60 4 (SqRed⁺ 54 6 (SqRed⁺ 51 3 (SqRed⁺ 48 3 u)))) (SqRed⁺ 58 6 (SqRed⁺ 55 3 (SqRed⁺ 51 4 (SqRed⁺ 48 3 u))))
    axis48 u = AtClass.split 10 48 u
      (word (1 ∷ 12 ∷ 3 ∷ []))
      (word (4 ∷ 6 ∷ 3 ∷ 3 ∷ []))
      (word (6 ∷ 3 ∷ 4 ∷ 3 ∷ [])) refl

    axis51 : (u : fst (H U 51)) → SqRed⁺ 52 12 (SqRed⁺ 51 1 u) ≡
      AbGroupStr._+_ (snd (H U 64)) (SqRed⁺ 60 4 (SqRed⁺ 54 6 (SqRed⁺ 52 2 (SqRed⁺ 51 1 u)))) (SqRed⁺ 60 4 (SqRed⁺ 52 8 (SqRed⁺ 51 1 u)))
    axis51 u = AtClass.split 10 51 u
      (word (12 ∷ 1 ∷ []))
      (word (4 ∷ 6 ∷ 2 ∷ 1 ∷ []))
      (word (4 ∷ 8 ∷ 1 ∷ [])) refl

    ninth : (u : fst (H U 51)) → SqRed⁺ 52 12 (SqRed⁺ 51 1 u) ≡
      AbGroupStr._+_ (snd (H U 64)) (SqRed⁺ 60 4 (SqRed⁺ 51 9 u)) (SqRed⁺ 63 1 (SqRed⁺ 53 10 (SqRed⁺ 51 2 u)))
    ninth u = AtClass.split 10 51 u (word (12 ∷ 1 ∷ [])) (word (4 ∷ 9 ∷ [])) (word (1 ∷ 10 ∷ 2 ∷ [])) refl

    mixed : (u : fst (H U 51)) → SqRed⁺ 58 6 (SqRed⁺ 55 3 (SqRed⁺ 52 3 (SqRed⁺ 51 1 u))) ≡ 0ₕ∙ 64
    mixed u = AtClass.zero 10 51 u (word (6 ∷ 3 ∷ 3 ∷ 1 ∷ [])) refl

-- Column six cancels the obstruction detected by Sq².
module Sixth (U : Pointed₀) where
  open CohomologyAdem.On U using (module AtClass)

  abstract
    ninth : (u : fst (H U 51)) → SqRed⁺ 59 1 (SqRed⁺ 51 8 u) ≡ SqRed⁺ 51 9 u
    ninth u = AtClass.same 10 51 u (word (1 ∷ 8 ∷ [])) (word (9 ∷ [])) refl

    first : (u : fst (H U 51)) → SqRed⁺ 60 1 (SqRed⁺ 59 1 (SqRed⁺ 51 8 u)) ≡ 0ₕ∙ 61
    first u = AtClass.zero 10 51 u (word (1 ∷ 1 ∷ 8 ∷ [])) refl

    second : (u : fst (H U 51)) → SqRed⁺ 60 2 (SqRed⁺ 59 1 (SqRed⁺ 51 8 u)) ≡ SqRed⁺ 52 10 (SqRed⁺ 51 1 u)
    second u = AtClass.same 10 51 u (word (2 ∷ 1 ∷ 8 ∷ [])) (word (10 ∷ 1 ∷ [])) refl

-- Adem identities for the two high obstructions and the integral top class.
module Top (U : Pointed₀) where
  open CohomologyAdem.On U using (module AtClass)

  abstract
    middle : (u : fst (H U 51)) → SqRed⁺ 60 2 (SqRed⁺ 54 6 (SqRed⁺ 51 3 u)) ≡ 0ₕ∙ 62
    middle u = AtClass.zero 10 51 u (word (2 ∷ 6 ∷ 3 ∷ [])) refl

    on-four : (u : fst (H U 51)) → SqRed⁺ 55 7 (SqRed⁺ 51 4 u) ≡ 0ₕ∙ 62
    on-four u = AtClass.zero 10 51 u (word (7 ∷ 4 ∷ [])) refl

    on-six : (u : fst (H U 51)) → SqRed⁺ 60 2 (SqRed⁺ 54 6 (SqRed⁺ 52 2 (SqRed⁺ 51 1 u))) ≡ SqRed⁺ 55 7 (SqRed⁺ 52 3 (SqRed⁺ 51 1 u))
    on-six u = AtClass.same 10 51 u (word (2 ∷ 6 ∷ 2 ∷ 1 ∷ [])) (word (7 ∷ 3 ∷ 1 ∷ [])) refl

    on-eight : (u : fst (H U 51)) → SqRed⁺ 60 2 (SqRed⁺ 52 8 (SqRed⁺ 51 1 u)) ≡ SqRed⁺ 52 10 (SqRed⁺ 51 1 u)
    on-eight u = AtClass.same 10 51 u (word (2 ∷ 8 ∷ 1 ∷ [])) (word (10 ∷ 1 ∷ [])) refl

    seventh : (u : fst (H U 51)) → SqRed⁺ 61 2 (SqRed⁺ 54 7 (SqRed⁺ 52 2 (SqRed⁺ 51 1 u))) ≡
      AbGroupStr._+_ (snd (H U 63)) (SqRed⁺ 55 8 (SqRed⁺ 52 3 (SqRed⁺ 51 1 u))) (SqRed⁺ 62 1 (SqRed⁺ 54 8 (SqRed⁺ 52 2 (SqRed⁺ 51 1 u))))
    seventh u = AtClass.split 10 51 u
      (word (2 ∷ 7 ∷ 2 ∷ 1 ∷ []))
      (word (8 ∷ 3 ∷ 1 ∷ []))
      (word (1 ∷ 8 ∷ 2 ∷ 1 ∷ [])) refl

    middle-top : (u : fst (H U 48)) → SqRed⁺ 61 2 (SqRed⁺ 60 1 (SqRed⁺ 54 6 (SqRed⁺ 51 3 (SqRed⁺ 48 3 u)))) ≡ 0ₕ∙ 63
    middle-top u = AtClass.zero 10 48 u (word (2 ∷ 1 ∷ 6 ∷ 3 ∷ 3 ∷ [])) refl

    on-six-top : (u : fst (H U 51)) → SqRed⁺ 61 2 (SqRed⁺ 60 1 (SqRed⁺ 54 6 (SqRed⁺ 52 2 (SqRed⁺ 51 1 u)))) ≡ SqRed⁺ 61 2 (SqRed⁺ 54 7 (SqRed⁺ 52 2 (SqRed⁺ 51 1 u)))
    on-six-top u = AtClass.same 10 51 u (word (2 ∷ 1 ∷ 6 ∷ 2 ∷ 1 ∷ [])) (word (2 ∷ 7 ∷ 2 ∷ 1 ∷ [])) refl

    on-eight-top : (u : fst (H U 51)) → SqRed⁺ 61 2 (SqRed⁺ 60 1 (SqRed⁺ 52 8 (SqRed⁺ 51 1 u))) ≡ 0ₕ∙ 63
    on-eight-top u = AtClass.zero 10 51 u (word (2 ∷ 1 ∷ 8 ∷ 1 ∷ [])) refl

    integral : (u : fst (H U 48)) → SqRed⁺ 55 8 (SqRed⁺ 51 4 (SqRed⁺ 48 3 u)) ≡ SqRed⁺ 62 1 (SqRed⁺ 54 8 (SqRed⁺ 50 4 (SqRed⁺ 48 2 u)))
    integral u = AtClass.same 10 48 u (word (8 ∷ 4 ∷ 3 ∷ [])) (word (1 ∷ 8 ∷ 4 ∷ 2 ∷ [])) refl

-- Relations on the suspended projective test objects and the two
-- successive Bockstein composites in the integral fibre comparison.
module Comparison (U : Pointed₀) where
  open IsGroupHom using (pres1)
  private
    module A = At U
    module G = AbGroupStr (snd A.V)
    open CohomologyAdem.On U using (module AtClass; isolate)

  abstract
    right : (u : fst (H U 47)) → SqRed⁺ 52 2 (SqRed⁺ 51 1 (SqRed⁺ 47 4 u))
      ≡ SqRed⁺ 48 6 (SqRed⁺ 47 1 u)
    right u = AtClass.same 7 47 u (word (2 ∷ 1 ∷ 4 ∷ [])) (word (6 ∷ 1 ∷ [])) refl

    secondary : (u : fst (H U 51)) → SqRed⁺ 55 5
      (SqRed⁺ 54 1 (SqRed⁺ 52 2 (SqRed⁺ 51 1 u))) ≡ 0ₕ∙ 60
    secondary u = AtClass.zero 7 51 u (word (5 ∷ 1 ∷ 2 ∷ 1 ∷ [])) refl

  module Pair (c : fst (H U 47)) (first : SqRed⁺ 47 1 c ≡ 0ₕ∙ 48)
    (third : SqRed⁺ 47 3 c ≡ 0ₕ∙ 50) where
    private
      drop₁ : (w : Word) → A.R.Words.evaluate w (A.R.Words.evaluate (1 ∷ []) (fst (A.R.embed 47) c)) ≡ G.0g
      drop₁ w = cong (A.R.Words.evaluate w)
        (sym (A.R.word-agrees 47 (1 ∷ []) c) ∙ cong (fst (A.R.embed 48)) first
          ∙ pres1 (snd (A.R.embed 48))) ∙ A.A.unit w

      drop₃ : (w : Word) → A.R.Words.evaluate w (A.R.Words.evaluate (3 ∷ []) (fst (A.R.embed 47) c)) ≡ G.0g
      drop₃ w = cong (A.R.Words.evaluate w)
        (sym (A.R.word-agrees 47 (3 ∷ []) c) ∙ cong (fst (A.R.embed 50)) third
          ∙ pres1 (snd (A.R.embed 50))) ∙ A.A.unit w

      erase : {x y : fst A.V} → x ≡ G.0g → x G.+ y ≡ y
      erase e = cong (G._+ _) e ∙ G.+IdL _

    abstract
      sixth : SqRed⁺ 53 6 (SqRed⁺ 51 2 (SqRed⁺ 47 4 c)) ≡ SqRed⁺ 49 10 (SqRed⁺ 47 2 c)
      sixth = A.R.faithful 59 _ _ (A.R.word-agrees 47 (6 ∷ 2 ∷ 4 ∷ []) c
        ∙ isolate 47 c 7 (6 ∷ 2 ∷ 4 ∷ []) ((11 ∷ 1 ∷ []) ∷ (9 ∷ 3 ∷ []) ∷
          (9 ∷ 2 ∷ 1 ∷ []) ∷ (8 ∷ 3 ∷ 1 ∷ []) ∷ (10 ∷ 2 ∷ []) ∷ []) refl
        ∙ erase (drop₁ (11 ∷ [])) ∙ erase (drop₃ (9 ∷ []))
        ∙ erase (drop₁ (9 ∷ 2 ∷ [])) ∙ erase (drop₁ (8 ∷ 3 ∷ []))
        ∙ G.+IdR _ ∙ sym (A.R.word-agrees 47 (10 ∷ 2 ∷ []) c))

      six : SqRed⁺ 53 6 (SqRed⁺ 49 4 (SqRed⁺ 47 2 c)) ≡ 0ₕ∙ 59
      six = AtClass.zero 7 47 c (word (6 ∷ 4 ∷ 2 ∷ [])) refl

      four : SqRed⁺ 55 4 (SqRed⁺ 53 2 (SqRed⁺ 49 4 (SqRed⁺ 47 2 c))) ≡ SqRed⁺ 49 10 (SqRed⁺ 47 2 c)
      four = A.R.faithful 59 _ _ (A.R.word-agrees 47 (4 ∷ 2 ∷ 4 ∷ 2 ∷ []) c
        ∙ isolate 47 c 7 (4 ∷ 2 ∷ 4 ∷ 2 ∷ []) ((8 ∷ 3 ∷ 1 ∷ []) ∷ (10 ∷ 2 ∷ []) ∷ []) refl
        ∙ erase (drop₁ (8 ∷ 3 ∷ [])) ∙ G.+IdR _ ∙ sym (A.R.word-agrees 47 (10 ∷ 2 ∷ []) c))
