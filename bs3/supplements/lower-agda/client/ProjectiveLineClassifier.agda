{-# OPTIONS --safe --cubical --guardedness #-}
module ProjectiveLineClassifier where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt)
import Cubical.HITs.Join as J
import Cubical.HITs.Pushout as P
import Cubical.HITs.Susp as S
import SyntheticGeometry.PathProjective as Projective
import SyntheticGeometry.SigmaConstructions as ΣHIT

-- The meridian has the direction determined by the first coordinate
-- followed by the reverse of the second. Both cap markings are retained.
module Line {ℓ} (B : Type ℓ) (b₀ : B) where
  module Stage = Projective.Projective B b₀
  module D = ΣHIT.SigmaJoin (b₀ ≡_) (b₀ ≡_)
  Ω = b₀ ≡ b₀

  private
    difference : D.pairs → Ω
    difference (b , u , v) = u ∙∙ refl ∙∙ sym v

    at-refl : (u : Ω) → difference (b₀ , u , refl) ≡ u
    at-refl u = doubleCompPath-elim u refl refl ∙ sym (rUnit (u ∙ refl)) ∙ sym (rUnit u)

    center : Ω → D.pairs
    center u = b₀ , u , refl

    contract-pair : (b : B) (v u : b₀ ≡ b) → center (difference (b , u , v)) ≡ (b , u , v)
    contract-pair b v = J (λ b v → (u : b₀ ≡ b) → center (difference (b , u , v)) ≡ (b , u , v))
      (λ u → cong center (at-refl u)) v

    pairs-equiv : D.pairs ≃ Ω
    pairs-equiv = isoToEquiv (iso difference center at-refl (λ { (b , u , v) → contract-pair b v u }))

    raw : Stage.HP 1 ≃ S.Susp Ω
    raw = compEquiv D.sigma-join-pushout
      (compEquiv (P.pushoutEquiv D.left D.right (λ _ → tt) (λ _ → tt)
        pairs-equiv Stage.HP0-equiv Stage.HP0-equiv refl refl) P.PushoutSusp≃Susp)

  read : Stage.HP 1 → S.Susp Ω
  read (b , J.inl u) = S.north
  read (b , J.inr v) = S.south
  read (b , J.push u v i) = S.merid (difference (b , u , v)) i

  private
    compute : (z : Stage.HP 1) → read z ≡ raw .fst z
    compute (b , J.inl u) = refl
    compute (b , J.inr v) = refl
    compute (b , J.push u v i) j = P.PushoutSusp→Susp
      (doubleCompPath-filler refl (P.push (difference (b , u , v))) refl j i)

  chart : Stage.HP 1 ≃ S.Susp Ω
  chart = read , subst isEquiv (sym (funExt compute)) (raw .snd)

  evaluate : S.Susp Ω → B
  evaluate S.north = b₀
  evaluate S.south = b₀
  evaluate (S.merid p i) = p i

  classifier : (z : Stage.HP 1) → evaluate (read z) ≡ Stage.classifier 1 z
  classifier (b , J.inl u) = u
  classifier (b , J.inr v) = v
  classifier (b , J.push u v i) j = doubleCompPath-filler u refl (sym v) (~ j) i
