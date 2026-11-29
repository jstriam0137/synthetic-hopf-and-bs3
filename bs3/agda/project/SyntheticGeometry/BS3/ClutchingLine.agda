{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.ClutchingLine where

-- The suspension clutching line is the actual first projective stage.
-- The displayed homotopy records its classifier on whole meridians.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Homotopy.Loopspace using (Ω)
import Cubical.HITs.Susp as S
import Cubical.HITs.Pushout as P
import SyntheticGeometry.SigmaConstructions as Sigma
import SyntheticGeometry.PathProjective as Projective

module Construction {ℓ ℓB : Level} (X : Pointed ℓ) (B : Pointed ℓB) (e : X ≃∙ Ω B) where
  module HP = Projective.Projective (typ B) (pt B) using (HP; HP∙)
  module D = Sigma.SigmaJoin (λ b → pt B ≡ b) (λ b → pt B ≡ b)
    using (pairs; left; right; sigma-join-pushout)

  private
    node : Unit ≃ singl (pt B)
    node = isoToEquiv (iso (λ _ → pt B , refl) (λ _ → tt)
      (isContrSingl (pt B) .snd) (λ { tt → refl }))

    edge-forward : typ X → D.pairs
    edge-forward a = pt B , sym (e .fst .fst a) , refl
    edge-backward : D.pairs → typ X
    edge-backward (b , p , q) = invEq (e .fst) (q ∙ sym p)
    edge-section : (z : D.pairs) → edge-forward (edge-backward z) ≡ z
    edge-section (b , p , q) = J
      (λ b q → (p : pt B ≡ b) → edge-forward (invEq (e .fst) (q ∙ sym p)) ≡ (b , p , q))
      (λ p → cong {A = pt B ≡ pt B} {B = λ _ → D.pairs} (λ r → pt B , r , refl)
        (cong sym (secEq (e .fst) (refl ∙ sym p))
          ∙ cong sym (sym (lUnit (sym p))))) q p
    edge-retraction : (a : typ X) → edge-backward (edge-forward a) ≡ a
    edge-retraction a = cong (invEq (e .fst)) (sym (lUnit (e .fst .fst a)))
      ∙ retEq (e .fst) a
    edge : typ X ≃ D.pairs
    edge = isoToEquiv (iso edge-forward edge-backward edge-section edge-retraction)

    left-square : (a : typ X) → node .fst tt ≡ D.left (edge .fst a)
    left-square a i = e .fst .fst a (~ i) , λ j → e .fst .fst a (~ (i ∧ j))

    flattened-line : P.Pushout (λ (_ : typ X) → tt) (λ _ → tt) ≃ P.Pushout D.left D.right
    flattened-line = P.pushoutEquiv (λ _ → tt) (λ _ → tt) D.left D.right
      edge node node (funExt left-square) refl

  line : S.Susp (typ X) ≃ HP.HP 1
  line = compEquiv (invEquiv P.PushoutSusp≃Susp)
    (compEquiv flattened-line (invEquiv D.sigma-join-pushout))

  pointed-line : (S.Susp (typ X) , S.north) ≃∙ HP.HP∙ 1
  pointed-line = line , refl

  classifier : S.Susp (typ X) → typ B
  classifier S.north = pt B
  classifier S.south = pt B
  classifier (S.merid a i) = e .fst .fst a (~ i)

  private
    base-map : P.Pushout D.left D.right → typ B
    base-map z = fst (invEq D.sigma-join-pushout z)

    meridian-beta : (a : typ X)
      → cong (λ z → fst (line .fst z)) (S.merid a) ≡ sym (e .fst .fst a)
    meridian-beta a =
      cong-∙∙ base-map (λ i → P.inl (left-square a i)) (P.push (edge .fst a)) refl
      ∙ doubleCompPath-elim (sym (e .fst .fst a)) refl refl
      ∙ sym (rUnit (sym (e .fst .fst a) ∙ refl))
      ∙ sym (rUnit (sym (e .fst .fst a)))

  over : (b : S.Susp (typ X)) → fst (line .fst b) ≡ classifier b
  over S.north = refl
  over S.south = refl
  over (S.merid a i) j = meridian-beta a j i
