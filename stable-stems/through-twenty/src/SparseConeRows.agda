{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SparseConeRows where

-- For both readings needed over the coextension γ, the attaching
-- cone has degrees 60, 61, 63 and 67. Only Sq⁴ reaches its top.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.List using (_∷_; [])
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import AdamsTerms using (module At; H)

private module SparseConeSquares where
  -- A four-dimensional jump survives on the cone of a coextension
  -- of ν. The six- and seven-dimensional jumps are forced to vanish
  -- by the gaps on either side of the three upper cells.
  open import Cubical.Data.Nat using (ℕ)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom)
  open IsGroupHom

  Gap : Pointed₀ → ℕ → Type₀
  Gap C k = (u : fst (H C k)) → u ≡ 0ₕ∙ k

  module Along (C : Pointed₀) (gap₂ : Gap C 62) (gap₅ : Gap C 65) (gap₆ : Gap C 66) where
    private
      module A = At C
      module T = AbGroupStr (snd A.V)
      module R = A.R using (module Words; embed; faithful; square; word-agrees)

    abstract
      seven : (u : fst (H C 60)) → SqRed⁺ 60 7 u ≡ 0ₕ∙ 67
      seven u = R.faithful 67 _ _
        (R.square 60 7 u ∙ sym (T.+IdR _) ∙ sym (A.A.reduced 2 (1 ∷ 6 ∷ []) (fst (R.embed 60) u))
          ∙ sym (R.word-agrees 60 (1 ∷ 6 ∷ []) u)
          ∙ cong (fst (R.embed 67)) (cong (SqRed⁺ 66 1) (gap₆ _) ∙ pres1 (snd (SqRed⁺Hom 66 1))))

      six : (u : fst (H C 61)) → SqRed⁺ 61 6 u ≡ 0ₕ∙ 67
      six u = R.faithful 67 _ _
        (R.square 61 6 u ∙ sym (T.+IdR _) ∙ sym (T.+IdL _)
          ∙ cong (λ z → z T.+ (R.Words.evaluate (6 ∷ []) (fst (R.embed 61) u) T.+ T.0g)) (sym left)
          ∙ sym (A.A.reduced 2 (2 ∷ 4 ∷ []) (fst (R.embed 61) u))
          ∙ sym (R.word-agrees 61 (2 ∷ 4 ∷ []) u)
          ∙ cong (fst (R.embed 67)) (cong (SqRed⁺ 65 2) (gap₅ _) ∙ pres1 (snd (SqRed⁺Hom 65 2))))
        where
        left : R.Words.evaluate (5 ∷ 1 ∷ []) (fst (R.embed 61) u) ≡ T.0g
        left = sym (R.word-agrees 61 (5 ∷ 1 ∷ []) u)
          ∙ cong (fst (R.embed 67)) (cong (SqRed⁺ 62 5) (gap₂ _) ∙ pres1 (snd (SqRed⁺Hom 62 5)))
          ∙ pres1 (snd (R.embed 67))

open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order using (_<_; <-+ˡ)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom; SqRed⁺-natural)
open import SteenrodChains using (Chain; _#_)
open import StableProfiles using (P4; P5; R5; R6)
open import FreeSteenrodLayer using (module Layer)
open SparseConeSquares using (Gap; module Along)
import RestrictRow
open IsGroupHom

module Four = Layer P4 41 using (L; expression; term; fundamental; module C)
module Five = Layer P5 40 using (L; expression; term; fundamental; module C)
private
  module A = At Four.L
  module B = At Five.L using (module R)
  tail : Chain → Chain
  tail [] = []
  tail (x ∷ l) = l
  drop3 : Chain → Chain
  drop3 l = tail (tail (tail l))
  drop5 : Chain → Chain
  drop5 l = tail (tail (drop3 l))
  abstract
    t48 : Four.term 25 (8 # (1 ∷ [])) ≡ (SqRed⁺ 66 1 (Four.fundamental 8))
    t48 = A.R.faithful 67 _ _ (Four.C.actual 25 (8 # (1 ∷ [])) refl
      ∙ sym (A.R.word-agrees 66 (1 ∷ []) (Four.fundamental 8)))

    t45 : Four.term 25 (5 # (4 ∷ [])) ≡ (SqRed⁺ 63 4 (Four.fundamental 5))
    t45 = A.R.faithful 67 _ _ (Four.C.actual 25 (5 # (4 ∷ [])) refl
      ∙ sym (A.R.word-agrees 63 (4 ∷ []) (Four.fundamental 5)))

    t43 : Four.term 25 (3 # (7 ∷ [])) ≡ (SqRed⁺ 60 7 (Four.fundamental 3))
    t43 = A.R.faithful 67 _ _ (Four.C.actual 25 (3 # (7 ∷ [])) refl
      ∙ sym (A.R.word-agrees 60 (7 ∷ []) (Four.fundamental 3)))

    t58 : Five.term 26 (8 # (1 ∷ [])) ≡ (SqRed⁺ 66 1 (Five.fundamental 8))
    t58 = B.R.faithful 67 _ _ (Five.C.actual 26 (8 # (1 ∷ [])) refl
      ∙ sym (B.R.word-agrees 66 (1 ∷ []) (Five.fundamental 8)))

    t57 : Five.term 26 (7 # (2 ∷ 1 ∷ [])) ≡ (SqRed⁺ 65 2 (SqRed⁺ 64 1 (Five.fundamental 7)))
    t57 = B.R.faithful 67 _ _ (Five.C.actual 26 (7 # (2 ∷ 1 ∷ [])) refl
      ∙ sym (B.R.word-agrees 64 (2 ∷ 1 ∷ []) (Five.fundamental 7)))

    t56 : Five.term 26 (6 # (4 ∷ [])) ≡ (SqRed⁺ 63 4 (Five.fundamental 6))
    t56 = B.R.faithful 67 _ _ (Five.C.actual 26 (6 # (4 ∷ [])) refl
      ∙ sym (B.R.word-agrees 63 (4 ∷ []) (Five.fundamental 6)))

    t55 : Five.term 26 (5 # (6 ∷ [])) ≡ (SqRed⁺ 61 6 (Five.fundamental 5))
    t55 = B.R.faithful 67 _ _ (Five.C.actual 26 (5 # (6 ∷ [])) refl
      ∙ sym (B.R.word-agrees 61 (6 ∷ []) (Five.fundamental 5)))

    t53 : Five.term 26 (3 # (7 ∷ [])) ≡ (SqRed⁺ 60 7 (Five.fundamental 3))
    t53 = B.R.faithful 67 _ _ (Five.C.actual 26 (3 # (7 ∷ [])) refl
      ∙ sym (B.R.word-agrees 60 (7 ∷ []) (Five.fundamental 3)))

module On (C : Pointed₀)
  (small : (d : ℕ) → 2 + d < 60 → Gap C (2 + d))
  (gap₂ : Gap C 62) (gap₅ : Gap C 65) (gap₆ : Gap C 66) where
  private
    module G = AbGroupStr (snd (H C 67))
    module S = Along C gap₂ gap₅ gap₆ using (seven; six)
    module R₄ = RestrictRow.AtLayer P4 40 25 using (module On)
    module R₅ = RestrictRow.AtLayer P5 39 26 using (module On)

    module Fold {L : Pointed₀} (f : C →∙ L) where
      h = coHomHom∙ {G = ℤ/2} 67 f
      skip : (x y : fst (H L 67)) → fst h x ≡ 0ₕ∙ 67 →
        fst h (AbGroupStr._+_ (snd (H L 67)) x y) ≡ fst h y
      skip x y p = pres· (snd h) x y ∙ cong (G._+ fst h y) p ∙ G.+IdL _
      keep : (x y : fst (H L 67)) → fst h y ≡ 0ₕ∙ 67 →
        fst h (AbGroupStr._+_ (snd (H L 67)) x y) ≡ fst h x
      keep x y p = pres· (snd h) x y ∙ cong (fst h x G.+_) p ∙ G.+IdR _

      first : (x : fst (H L 66)) → fst h (SqRed⁺ 66 1 x) ≡ 0ₕ∙ 67
      first x = SqRed⁺-natural 66 1 f x ∙ cong (SqRed⁺ 66 1) (gap₆ _)
        ∙ pres1 (snd (SqRed⁺Hom 66 1))

      odd : (x : fst (H L 60)) → fst h (SqRed⁺ 60 7 x) ≡ 0ₕ∙ 67
      odd x = SqRed⁺-natural 60 7 f x ∙ S.seven _

  abstract
    fourth : (f : C →∙ Four.L) →
      coHomFun∙ 67 f (Four.expression 25 (R5 8)) ≡
      SqRed⁺ 63 4 (coHomFun∙ 63 f (Four.fundamental 5))
    fourth f =
      skip (Four.term 25 (8 # (1 ∷ []))) (Four.expression 25 (tail (R5 8)))
        (cong (fst h) t48 ∙ first (Four.fundamental 8))
      ∙ keep (Four.term 25 (5 # (4 ∷ []))) (Four.expression 25 (tail (tail (R5 8))))
        (skip (Four.term 25 (3 # (7 ∷ []))) (Four.expression 25 (drop3 (R5 8)))
          (cong (fst h) t43 ∙ odd (Four.fundamental 3)) ∙ R.vanishes (drop3 (R5 8)) tt)
      ∙ cong (fst h) t45 ∙ SqRed⁺-natural 63 4 f (Four.fundamental 5)
      where
      open Fold f
      module R = R₄.On 18 (7 , refl) {C} (λ i j → small _ (<-+ˡ {k = 42} j)) f

    fifth : (f : C →∙ Five.L) →
      coHomFun∙ 67 f (Five.expression 26 (R6 7)) ≡
      SqRed⁺ 63 4 (coHomFun∙ 63 f (Five.fundamental 6))
    fifth f =
      skip (Five.term 26 (8 # (1 ∷ []))) (Five.expression 26 (tail (R6 7)))
        (cong (fst h) t58 ∙ first (Five.fundamental 8))
      ∙ skip (Five.term 26 (7 # (2 ∷ 1 ∷ []))) (Five.expression 26 (tail (tail (R6 7))))
        (cong (fst h) t57 ∙ SqRed⁺-natural 65 2 f (SqRed⁺ 64 1 (Five.fundamental 7))
          ∙ cong (SqRed⁺ 65 2) (gap₅ _) ∙ pres1 (snd (SqRed⁺Hom 65 2)))
      ∙ keep (Five.term 26 (6 # (4 ∷ []))) (Five.expression 26 (drop3 (R6 7)))
        (skip (Five.term 26 (5 # (6 ∷ []))) (Five.expression 26 (tail (drop3 (R6 7))))
          (cong (fst h) t55 ∙ SqRed⁺-natural 61 6 f (Five.fundamental 5) ∙ S.six _)
          ∙ skip (Five.term 26 (3 # (7 ∷ []))) (Five.expression 26 (drop5 (R6 7)))
            (cong (fst h) t53 ∙ odd (Five.fundamental 3)) ∙ R.vanishes (drop5 (R6 7)) tt)
      ∙ cong (fst h) t56 ∙ SqRed⁺-natural 63 4 f (Five.fundamental 6)
      where
      open Fold f
      module R = R₅.On 19 (7 , refl) {C} (λ i j → small _ (<-+ˡ {k = 41} j)) f
