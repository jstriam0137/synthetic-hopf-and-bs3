{-# OPTIONS --lossy-unification --syntactic-equality=1 --safe --cubical --guardedness #-}
module WordTest where

-- The diagonal comparison in degree q+3 computes the restriction
-- along the double suspension unit in degree q.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.HITs.Susp using (toSuspPointed; Susp∙)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→const)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM≃ΩEM+1∙)
open import FibreCohomology using (pull)
import WordRestriction

private
  module Twice {B X : Type₀} (j : X → B) (L : Pointed₀) (h : isHomogeneous L)
    (f : B → typ L) where
    r = pull j (typ L)

    abstract
      extract : isEquiv (cong {x = refl} {y = refl} (cong {x = f} {y = f} r)) →
        isEquiv (pull j (typ (Ω (Ω L))))
      extract e = subst (λ P → isEquiv (restrict P)) (sym (funExt λ b →
        cong (λ A → typ (Ω (Ω A))) (h (f b))))
        (isoToIsEquiv (compIso start (compIso (equivToIso (_ , e)) end)))
        where
        restrict : (P : B → Type₀) → ((b : B) → P b) → ((x : X) → P (j x))
        restrict P g x = g (j x)
        P : B → Type₀
        P b = typ (Ω (Ω (typ L , f b)))
        start : Iso ((b : B) → P b) (refl {x = f} ≡ refl)
        Iso.fun start w i k b = w b i k
        Iso.inv start w b i k = w i k b
        Iso.sec start _ = refl
        Iso.ret start _ = refl
        end : Iso (refl {x = r f} ≡ refl) ((x : X) → P (j x))
        Iso.fun end w x i k = w i k x
        Iso.inv end w i k x = w x i k
        Iso.sec end _ = refl
        Iso.ret end _ = refl

module On (X : Pointed₀) (c : isConnected 3 (typ (Ω (Susp∙ (typ (Susp∙ (typ X)))))))
  (A : AbGroup ℓ-zero) (q : ℕ) where
  Z = EM∙ A (4 + q)
  module R = WordRestriction.On X Z c
  open R using (B; module W; j; S; Y; L; T)
  private
    s : (b : typ B) → W.D b
    s b = const∙ _ _ , cong (λ f → fst f b) (Ω→const {A = R.R} {B = Z})
    f : typ (Ω B) → typ L
    f = W.read refl (s refl)
    level : isOfHLevel (6 + q) T
    level = isOfHLevelΣ (6 + q) (isOfHLevelΠ (6 + q) (λ _ → hLevelEM A (4 + q)))
      (λ _ → isOfHLevelPath (6 + q) (hLevelEM A (4 + q)) _ _)
    path : EM∙ A q ≡ Ω (Ω L)
    path = EM≃ΩEM+1∙ {G = A} q ∙ cong Ω (EM≃ΩEM+1∙ {G = A} (1 + q))
      ∙ cong (Ω ∘ Ω) (EM≃ΩEM+1∙ {G = A} (2 + q))
      ∙ cong (Ω ∘ Ω ∘ Ω) (EM≃ΩEM+1∙ {G = A} (3 + q))

  abstract
    restriction : isEquiv W.compare → isEquiv (pull (fst j) (EM A q))
    restriction e = subst (λ X → isEquiv (pull (fst j) (typ X))) (sym path)
      (Twice.extract (fst j) L (isHomogeneousPath _ _) f
        (R.twice (5 + q) level (isOfHLevelPath (6 + q) (hLevelEM A (4 + q)) _ _) e s))
