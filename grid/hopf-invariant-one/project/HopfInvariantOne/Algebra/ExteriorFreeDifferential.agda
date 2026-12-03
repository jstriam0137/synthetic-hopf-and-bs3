{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ExteriorFreeDifferential where

-- The finite exterior total differential is defined on an actual free
-- module by its coefficient-ring-linear extension. Every term has an
-- explicit destination whose total homological degree is one lower.
-- The recursive coefficient-pair formulas will identify this map with
-- the actual tensor differential and its checked contraction.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc) renaming (_+_ to _+ᴺ_)
open import Cubical.Data.Nat.Properties using (+-suc)
open import Cubical.Data.List.Base using (List; []; _∷_; map)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Ring.Properties
open import Cubical.Algebra.Module.Base
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import Cubical.Algebra.DirectSum.DirectSumHIT.Base as DS
import Cubical.Algebra.DirectSum.DirectSumHIT.UniversalProperty as UP
import HopfInvariantOne.Algebra.FreeModule as FM
import HopfInvariantOne.Algebra.ExteriorTensorBasis as B
import HopfInvariantOne.Algebra.DirectSumSelection as Selection

module At (n : ℕ) where
  private module F = FM.Construction (CommRing→Ring (B.Ring n)) (B.Index n)
  open F using (Free; Group; inclusion; generator; scalar; scalar-generator; extend; extend-on-generator) public

record Step (n : ℕ) (i : B.Index n) : Type₀ where
  field
    destination : B.Index n
    coefficient : B.Coefficient n .fst
    lowers : suc (B.degree n destination) ≡ B.degree n i

private
  liftStep : (n k : ℕ) {i : B.Index n} → Step n i → Step (suc n) (k , i)
  liftStep n k s .Step.destination = k , s .Step.destination
  liftStep n k s .Step.coefficient = s .Step.coefficient , CommRingStr.0r (B.Ring n .snd)
  liftStep n k s .Step.lowers = sym (+-suc k (B.degree n (s .Step.destination)))
    ∙ cong (k +ᴺ_) (s .Step.lowers)

  firstStep : (n k : ℕ) (i : B.Index n) → Step (suc n) (suc k , i)
  firstStep n k i .Step.destination = k , i
  firstStep n k i .Step.coefficient = CommRingStr.0r (B.Ring n .snd) , CommRingStr.1r (B.Ring n .snd)
  firstStep n k i .Step.lowers = refl

steps : (n : ℕ) (i : B.Index n) → List (Step n i)
steps zero i = []
steps (suc n) (zero , i) = map (liftStep n zero) (steps n i)
steps (suc n) (suc k , i) = firstStep n k i ∷ map (liftStep n (suc k)) (steps n i)

sumSteps : (n : ℕ) {i : B.Index n} → List (Step n i) → At.Free n .fst
sumSteps n [] = AbGroupStr.0g (At.Group n .snd)
sumSteps n (s ∷ ss) = AbGroupStr._+_ (At.Group n .snd)
  (At.inclusion n (s .Step.destination) .fst (s .Step.coefficient)) (sumSteps n ss)

differential : (n : ℕ) → LeftModuleHom (At.Free n) (At.Free n)
differential n = At.extend n (At.Free n) (λ i → sumSteps n (steps n i))

additive : (n : ℕ) → AbGroupHom (At.Group n) (At.Group n)
additive n = FM.Maps.underlying (CommRing→Ring (B.Ring n)) (differential n)

on-generator : (n : ℕ) (i : B.Index n)
  → differential n .fst (At.generator n i) ≡ sumSteps n (steps n i)
on-generator n = At.extend-on-generator n (At.Free n) (λ i → sumSteps n (steps n i))

on-coefficient : (n : ℕ) (i : B.Index n) (r : B.Coefficient n .fst)
  → differential n .fst (At.inclusion n i .fst r)
    ≡ At.scalar n r .fst (differential n .fst (At.generator n i))
on-coefficient n i r = cong (differential n .fst) (sym (At.scalar-generator n i r))
  ∙ IsLeftModuleHom.pres⋆ (differential n .snd) r (At.generator n i)

module Successor (n : ℕ) where
  private
    module R = CommRingStr (B.Ring n .snd)
    module RT = RingTheory (CommRing→Ring (B.Ring n))
    module S = Selection.Construction (B.Index n) (λ _ → B.Coefficient n)
    module T = AbGroupStr (At.Group (suc n) .snd)
    module F = At n
    module N = At (suc n)

  include include-u : (k : ℕ) → AbGroupHom F.Group N.Group
  include k = UP.⊕HIT→H-hom (B.Index n) S.Carrier S.structure N.Group
    (λ i → (λ r → N.inclusion (k , i) .fst (r , R.0r)) , makeIsGroupHom
      (λ r s → cong (N.inclusion (k , i) .fst) (ΣPathP (refl , sym (R.+IdL R.0r)))
        ∙ IsGroupHom.pres· (N.inclusion (k , i) .snd) (r , R.0r) (s , R.0r)))
  include-u k = UP.⊕HIT→H-hom (B.Index n) S.Carrier S.structure N.Group
    (λ i → (λ r → N.inclusion (k , i) .fst (R.0r , r)) , makeIsGroupHom
      (λ r s → cong (N.inclusion (k , i) .fst) (ΣPathP (sym (R.+IdL R.0r) , refl))
        ∙ IsGroupHom.pres· (N.inclusion (k , i) .snd) (R.0r , r) (R.0r , s)))

  expand-basis : (k : ℕ) (i : B.Index n) (r s : B.Coefficient n .fst)
    → N.inclusion (k , i) .fst (r , s)
      ≡ T._+_ (include k .fst (F.inclusion i .fst r)) (include-u k .fst (F.inclusion i .fst s))
  expand-basis k i r s = cong (N.inclusion (k , i) .fst)
      (ΣPathP (sym (R.+IdR r) , sym (R.+IdL s)))
    ∙ IsGroupHom.pres· (N.inclusion (k , i) .snd) (r , R.0r) (R.0r , s)

  scalar-include : (k : ℕ) (r s : B.Coefficient n .fst) (x : F.Group .fst)
    → N.scalar (r , s) .fst (include k .fst x)
      ≡ T._+_ (include k .fst (F.scalar r .fst x)) (include-u k .fst (F.scalar s .fst x))
  scalar-include k r s = S.hom-agreement N.Group
    (compGroupHom (include k) (N.scalar (r , s)))
    (addGroupHom F.Group N.Group
      (compGroupHom (F.scalar r) (include k)) (compGroupHom (F.scalar s) (include-u k)))
    (λ i a → cong (N.inclusion (k , i) .fst)
      (ΣPathP (refl , cong (R._+_ (R._·_ s a)) (RT.0RightAnnihilates r) ∙ R.+IdR (R._·_ s a)))
      ∙ expand-basis k i (R._·_ r a) (R._·_ s a))

  private
    sum-lift : (k : ℕ) {i : B.Index n} (ss : List (Step n i))
      → sumSteps (suc n) (map (liftStep n k) ss) ≡ include k .fst (sumSteps n ss)
    sum-lift k [] = sym (IsGroupHom.pres1 (include k .snd))
    sum-lift k (s ∷ ss) = cong (T._+_ (N.inclusion (k , s .Step.destination) .fst (s .Step.coefficient , R.0r)))
        (sum-lift k ss)
      ∙ sym (IsGroupHom.pres· (include k .snd)
        (F.inclusion (s .Step.destination) .fst (s .Step.coefficient)) (sumSteps n ss))

  generator-zero : (i : B.Index n)
    → differential (suc n) .fst (N.generator (zero , i))
      ≡ include zero .fst (differential n .fst (F.generator i))
  generator-zero i = on-generator (suc n) (zero , i)
    ∙ sum-lift zero (steps n i) ∙ cong (include zero .fst) (sym (on-generator n i))

  generator-successor : (k : ℕ) (i : B.Index n)
    → differential (suc n) .fst (N.generator (suc k , i))
      ≡ T._+_ (N.inclusion (k , i) .fst (R.0r , R.1r))
        (include (suc k) .fst (differential n .fst (F.generator i)))
  generator-successor k i = on-generator (suc n) (suc k , i)
    ∙ cong (T._+_ (N.inclusion (k , i) .fst (R.0r , R.1r)))
      (sum-lift (suc k) (steps n i)
        ∙ cong (include (suc k) .fst) (sym (on-generator n i)))

  basis-zero : (i : B.Index n) (r s : B.Coefficient n .fst)
    → differential (suc n) .fst (N.inclusion (zero , i) .fst (r , s))
      ≡ T._+_ (include zero .fst (differential n .fst (F.inclusion i .fst r)))
        (include-u zero .fst (differential n .fst (F.inclusion i .fst s)))
  basis-zero i r s = on-coefficient (suc n) (zero , i) (r , s)
    ∙ cong (N.scalar (r , s) .fst) (generator-zero i)
    ∙ scalar-include zero r s (differential n .fst (F.generator i))
    ∙ cong₂ T._+_ (cong (include zero .fst) (sym (on-coefficient n i r)))
        (cong (include-u zero .fst) (sym (on-coefficient n i s)))

  basis-successor : (k : ℕ) (i : B.Index n) (r s : B.Coefficient n .fst)
    → differential (suc n) .fst (N.inclusion (suc k , i) .fst (r , s))
      ≡ T._+_ (N.inclusion (k , i) .fst (R.0r , r))
        (T._+_ (include (suc k) .fst (differential n .fst (F.inclusion i .fst r)))
          (include-u (suc k) .fst (differential n .fst (F.inclusion i .fst s))))
  basis-successor k i r s = on-coefficient (suc n) (suc k , i) (r , s)
    ∙ cong (N.scalar (r , s) .fst) (generator-successor k i)
    ∙ IsGroupHom.pres· (N.scalar (r , s) .snd)
        (N.inclusion (k , i) .fst (R.0r , R.1r))
        (include (suc k) .fst (differential n .fst (F.generator i)))
    ∙ cong₂ T._+_
        (cong (N.inclusion (k , i) .fst) (ΣPathP
          (RT.0RightAnnihilates r ,
           cong₂ R._+_ (RT.0RightAnnihilates s) (R.·IdR r) ∙ R.+IdL r)))
        (scalar-include (suc k) r s (differential n .fst (F.generator i))
          ∙ cong₂ T._+_ (cong (include (suc k) .fst) (sym (on-coefficient n i r)))
            (cong (include-u (suc k) .fst) (sym (on-coefficient n i s))))
