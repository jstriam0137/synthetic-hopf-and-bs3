{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ExteriorGradedDifferential where

-- Literal free terms in every total homological degree. The differential
-- is linear over the actual finite exterior ring, includes into the
-- checked total differential, commutes with degree extraction, and
-- squares to zero. Degree zero has no outgoing total differential.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Nat.Properties using (injSuc; snotz; discreteℕ)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Empty as Empty using ()
open import Cubical.Relation.Nullary using (Dec; yes; no; ¬_)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Module.Base
open import Cubical.Algebra.Module.Properties
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import HopfInvariantOne.Algebra.FreeModule as FM
import HopfInvariantOne.Algebra.FreeDegreeSlices as Slice
import HopfInvariantOne.Algebra.ExteriorTensorBasis as B
import HopfInvariantOne.Algebra.ExteriorFreeDifferential as D
import HopfInvariantOne.Algebra.ExteriorFreeContraction as C
import HopfInvariantOne.Algebra.TensorContraction as TC

module Construction (n : ℕ) where
  private
    R = CommRing→Ring (B.Ring n)
    module All = D.At n
    module S = Slice.Construction R (B.Index n) (B.degree n)
    module AS = AbGroupStr (All.Group .snd)

  module At = S.At

  private
    grade-sum : (q : ℕ) {i : B.Index n} → B.degree n i ≡ suc q
      → List (D.Step n i) → At.Free q .fst
    grade-sum q p [] = AbGroupStr.0g (At.Group q .snd)
    grade-sum q p (s ∷ ss) = AbGroupStr._+_ (At.Group q .snd)
      (At.inclusion q (s .D.Step.destination , injSuc (s .D.Step.lowers ∙ p)) .fst (s .D.Step.coefficient))
      (grade-sum q p ss)

    include-sum : (q : ℕ) {i : B.Index n} (p : B.degree n i ≡ suc q)
      (ss : List (D.Step n i)) → At.include q .fst (grade-sum q p ss) ≡ D.sumSteps n ss
    include-sum q p [] = IsGroupHom.pres1 (At.include q .snd)
    include-sum q p (s ∷ ss) = IsGroupHom.pres· (At.include q .snd)
      (At.inclusion q (s .D.Step.destination , injSuc (s .D.Step.lowers ∙ p)) .fst (s .D.Step.coefficient))
      (grade-sum q p ss)
      ∙ cong (AS._+_ (All.inclusion (s .D.Step.destination) .fst (s .D.Step.coefficient))) (include-sum q p ss)

    generator-value : (q : ℕ) → At.Index (suc q) → At.Free q .fst
    generator-value q i = grade-sum q (i .snd) (D.steps n (i .fst))

  differential : (q : ℕ) → LeftModuleHom (At.Free (suc q)) (At.Free q)
  differential q = FM.Construction.extend R (At.Index (suc q)) (At.Free q) (generator-value q)

  additive : (q : ℕ) → AbGroupHom (At.Group (suc q)) (At.Group q)
  additive q = FM.Maps.underlying R {M = At.Free (suc q)} {N = At.Free q} (differential q)

  on-generator : (q : ℕ) (i : At.Index (suc q))
    → differential q .fst (At.generator (suc q) i) ≡ generator-value q i
  on-generator q = FM.Construction.extend-on-generator R (At.Index (suc q)) (At.Free q) (generator-value q)

  include-differential : (q : ℕ) (x : At.Free (suc q) .fst)
    → At.include q .fst (differential q .fst x)
      ≡ D.differential n .fst (At.include (suc q) .fst x)
  include-differential q = FM.Construction.hom-agreement R (At.Index (suc q)) All.Free
    (compLeftModuleHom (differential q) (At.include-linear q))
    (compLeftModuleHom (At.include-linear (suc q)) (D.differential n))
    (λ i → cong (At.include q .fst) (on-generator q i)
      ∙ include-sum q (i .snd) (D.steps n (i .fst)) ∙ sym (D.on-generator n (i .fst)))

  differential-squared : (q : ℕ) (x : At.Free (suc (suc q)) .fst)
    → differential q .fst (differential (suc q) .fst x) ≡ AbGroupStr.0g (At.Group q .snd)
  differential-squared q x = At.include-injective q
    {x = differential q .fst (differential (suc q) .fst x)}
    {y = AbGroupStr.0g (At.Group q .snd)}
    (include-differential q (differential (suc q) .fst x)
      ∙ cong (D.differential n .fst) (include-differential (suc q) x)
      ∙ TC.Contracted.differential-squared (C.At.contracted n) (At.include (suc (suc q)) .fst x)
      ∙ sym (IsGroupHom.pres1 (At.include q .snd)))

  private
    extract-selected-sum : (q : ℕ) {i : B.Index n} (p : B.degree n i ≡ suc q)
      (ss : List (D.Step n i))
      → At.extract q .fst (D.sumSteps n ss) ≡ grade-sum q p ss
    extract-selected-sum q p [] = IsGroupHom.pres1 (At.extract q .snd)
    extract-selected-sum q p (s ∷ ss) = IsGroupHom.pres· (At.extract q .snd)
      (All.inclusion (s .D.Step.destination) .fst (s .D.Step.coefficient)) (D.sumSteps n ss)
      ∙ cong₂ (AbGroupStr._+_ (At.Group q .snd))
        (At.selected q (s .D.Step.destination) (injSuc (s .D.Step.lowers ∙ p)) (s .D.Step.coefficient))
        (extract-selected-sum q p ss)

    extract-excluded-sum : (q : ℕ) {i : B.Index n} (unequal : ¬ B.degree n i ≡ suc q)
      (ss : List (D.Step n i))
      → At.extract q .fst (D.sumSteps n ss) ≡ AbGroupStr.0g (At.Group q .snd)
    extract-excluded-sum q unequal [] = IsGroupHom.pres1 (At.extract q .snd)
    extract-excluded-sum q unequal (s ∷ ss) = IsGroupHom.pres· (At.extract q .snd)
      (All.inclusion (s .D.Step.destination) .fst (s .D.Step.coefficient)) (D.sumSteps n ss)
      ∙ cong₂ (AbGroupStr._+_ (At.Group q .snd))
        (At.excluded q (s .D.Step.destination) (λ p → unequal (sym (s .D.Step.lowers) ∙ cong suc p))
          (s .D.Step.coefficient))
        (extract-excluded-sum q unequal ss)
      ∙ AbGroupStr.+IdL (At.Group q .snd) (AbGroupStr.0g (At.Group q .snd))

    extract-generator : (q : ℕ) (i : B.Index n)
      → At.extract q .fst (D.differential n .fst (All.generator i))
        ≡ differential q .fst (At.extract (suc q) .fst (All.generator i))
    extract-generator q i = cases (discreteℕ (B.degree n i) (suc q))
      where
      cases : Dec (B.degree n i ≡ suc q)
        → At.extract q .fst (D.differential n .fst (All.generator i))
          ≡ differential q .fst (At.extract (suc q) .fst (All.generator i))
      cases (yes p) = cong (At.extract q .fst) (D.on-generator n i)
        ∙ extract-selected-sum q p (D.steps n i)
        ∙ sym (on-generator q (i , p))
        ∙ sym (cong (differential q .fst) (At.selected (suc q) i p (CommRingStr.1r (B.Ring n .snd))))
      cases (no unequal) = cong (At.extract q .fst) (D.on-generator n i)
        ∙ extract-excluded-sum q unequal (D.steps n i)
        ∙ sym (IsLeftModuleHom.pres0 (differential q .snd))
        ∙ sym (cong (differential q .fst)
          (At.excluded (suc q) i unequal (CommRingStr.1r (B.Ring n .snd))))

  extract-differential : (q : ℕ) (x : All.Free .fst)
    → At.extract q .fst (D.differential n .fst x)
      ≡ differential q .fst (At.extract (suc q) .fst x)
  extract-differential q = FM.Construction.hom-agreement R (B.Index n) (At.Free q)
    (compLeftModuleHom (D.differential n) (At.extract-linear q))
    (compLeftModuleHom (At.extract-linear (suc q)) (differential q))
    (extract-generator q)

  private
    zero-sum : {i : B.Index n} → B.degree n i ≡ zero → (ss : List (D.Step n i))
      → D.sumSteps n ss ≡ AS.0g
    zero-sum p [] = refl
    zero-sum p (s ∷ ss) = Empty.rec (snotz (s .D.Step.lowers ∙ p))

  degree-zero-differential : (x : At.Free zero .fst)
    → D.differential n .fst (At.include zero .fst x) ≡ AS.0g
  degree-zero-differential = FM.Construction.hom-agreement R (At.Index zero) All.Free
    (compLeftModuleHom (At.include-linear zero) (D.differential n))
    (FM.Maps.zeroHom R (At.Free zero) All.Free)
    (λ i → D.on-generator n (i .fst) ∙ zero-sum (i .snd) (D.steps n (i .fst)))
