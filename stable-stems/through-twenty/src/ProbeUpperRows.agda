{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeUpperRows where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import AdamsTerms using (H; module At)
open import SuspendedProjectiveClass using (K)
open ST using (∣_∣₂)
open IsGroupHom

-- Among coordinates five through eight, the only nonzero
-- incidences on these rows are the first squares of five and six.
open import SteenrodChains using (Chain; _#_; Word; shift)
open import TwentyRelativeDomain using (P; R)

open import Cubical.Data.Unit using (Unit)
open import Cubical.Data.Empty using (⊥)
private
  Below : Chain → Type
  Below [] = Unit
  Below ((0 # _) ∷ l) = Below l
  Below ((1 # _) ∷ l) = Below l
  Below ((2 # _) ∷ l) = Below l
  Below ((3 # _) ∷ l) = Below l
  Below ((4 # _) ∷ l) = Below l
  Below (_ ∷ _) = ⊥
  tail : Chain → Chain
  tail [] = []
  tail (a ∷ l) = l

module Full (X : Pointed₀) (a : X →∙ K 62) (b : X →∙ K 60)
    (c : X →∙ K 62) (d : X →∙ K 63) (a₉ : X →∙ K 63) where
  entry : (i : ℕ) → X →∙ K (42 + shift P i)
  entry 5 = a
  entry 6 = b
  entry 7 = c
  entry 8 = d
  entry 9 = a₉
  entry _ = const∙ _ _

  module A = At X
  private module B = A.Classes P 41 (λ i → ∣ entry i ∣₂) using (actual; expression; term)
  private
    module Row (u : ℕ) where
      module G = AbGroupStr (snd (H X (42 + u)))
      abstract
        drop : (i : ℕ) (w : Word) (l : Chain) → ∣ entry i ∣₂ ≡ 0ₕ∙ (42 + shift P i) →
          B.expression u ((i # w) ∷ l) ≡ B.expression u l
        drop i w l z = cong (G._+ B.expression u l)
          (cong (fst (A.project (41 + u))) (cong (A.R.Words.evaluate w)
            (cong (fst (A.R.embed (42 + shift P i))) z ∙ pres1 (snd (A.R.embed (42 + shift P i))))
            ∙ A.A.unit w) ∙ pres1 (snd (A.project (41 + u))))
          ∙ G.+IdL _

        below : (l : Chain) → Below l → B.expression u l ≡ G.0g
        below [] e = refl
        below ((0 # w) ∷ l) e = drop 0 w l refl ∙ below l e
        below ((1 # w) ∷ l) e = drop 1 w l refl ∙ below l e
        below ((2 # w) ∷ l) e = drop 2 w l refl ∙ below l e
        below ((3 # w) ∷ l) e = drop 3 w l refl ∙ below l e
        below ((4 # w) ∷ l) e = drop 4 w l refl ∙ below l e
        below ((suc (suc (suc (suc (suc i)))) # w) ∷ l) ()

    module G = AbGroupStr (snd (H X 61))
    module H₀ = AbGroupStr (snd (H X 63))
    abstract
      first : B.term 19 (6 # (1 ∷ [])) ≡ SqRed⁺ 60 1 ∣ b ∣₂
      first = A.R.faithful 61 _ _ (B.actual 19 (6 # (1 ∷ [])) refl ∙ sym (A.R.square 60 1 ∣ b ∣₂))
      second : B.term 21 (5 # (1 ∷ [])) ≡ SqRed⁺ 62 1 ∣ a ∣₂
      second = A.R.faithful 63 _ _ (B.actual 21 (5 # (1 ∷ [])) refl ∙ sym (A.R.square 62 1 ∣ a ∣₂))

  abstract
    row₀ : B.expression 4 (R 0) ≡ 0ₕ∙ 46
    row₀ = Row.below 4 (R 0) tt
    row₁ : B.expression 11 (R 1) ≡ 0ₕ∙ 53
    row₁ = Row.below 11 (R 1) tt
    row₂ : B.expression 13 (R 2) ≡ 0ₕ∙ 55
    row₂ = Row.below 13 (R 2) tt
    row₃ : B.expression 18 (R 3) ≡ 0ₕ∙ 60
    row₃ = Row.below 18 (R 3) tt
    row₄ : B.expression 19 (R 4) ≡ SqRed⁺ 60 1 ∣ b ∣₂
    row₄ = cong₂ G._+_ first (Row.below 19 (tail (R 4)) tt) ∙ G.+IdR _
    row₅ : B.expression 21 (R 5) ≡ SqRed⁺ 62 1 ∣ a ∣₂
    row₅ = cong₂ H₀._+_ second (Row.below 21 (tail (R 5)) tt) ∙ H₀.+IdR _

module On (X : Pointed₀) (a : X →∙ K 62) (b : X →∙ K 60)
    (c : X →∙ K 62) (d : X →∙ K 63) =
  Full X a b c d (const∙ _ _)
