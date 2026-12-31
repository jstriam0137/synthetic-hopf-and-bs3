{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TowerProbeCalculus where

-- A degree-twelve dual operation on K(𝔽₂,51), with two
-- nonzero coefficients in the admissible basis.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import HopfInvariantOne.Algebra.AdmissibleWords using (Word)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal using (output)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom)
open import AdamsTerms using (H)
open import SteenrodCoefficient using (module B; module Window)
open IsGroupHom

weight : Word → Bool
weight (8 ∷ 3 ∷ 1 ∷ []) = true
weight (10 ∷ 2 ∷ []) = true
weight _ = false

module W = Window 50 12
open W using (X; u; module A)
private
  module P = Window 50 11
  module Q = Window 50 3
  module L = Window 50 2

module With (data-map : Σ[ χ ∈ W.Test ] W.Acts χ weight) where
  χv : AbGroupHom (H X 63) Scalars
  χv = fst data-map
  χv′ : AbGroupHom (H X 59) Scalars
  χv′ = compGroupHom (SqRed⁺Hom {A = X} 59 4) χv

  module E = W.Read χv weight (snd data-map)
  open E public using (word; accepted; bit)
  abstract
    compute : (fuel : ℕ) (w : Word) (e : output 51 w ≡ 63) → accepted fuel w →
      fst χv (subst (λ j → fst (H X j)) e (A.R.reduced-word 51 w u)) ≡ bit fuel w
    compute fuel w e a = E.project w e ∙ E.compute fuel w a

    direct : (fuel : ℕ) (w : Word) (x : fst (H X 63)) →
      fst (A.R.embed 63) x ≡ W.R.value w → accepted fuel w → fst χv x ≡ bit fuel w
    direct fuel w x p a = cong (fst χv) (sym (A.retract 62 x))
      ∙ cong (fst (W.probe χv)) p ∙ E.compute fuel w a

    read831 : fst χv (SqRed⁺ 55 8 (SqRed⁺ 52 3 (SqRed⁺ 51 1 u))) ≡ true
    read831 = direct 0 (8 ∷ 3 ∷ 1 ∷ []) (SqRed⁺ 55 8 (SqRed⁺ 52 3 (SqRed⁺ 51 1 u)))
      (A.R.word-agrees 51 (8 ∷ 3 ∷ 1 ∷ []) u) tt

    read102 : fst χv (SqRed⁺ 53 10 (SqRed⁺ 51 2 u)) ≡ true
    read102 = direct 0 (10 ∷ 2 ∷ []) (SqRed⁺ 53 10 (SqRed⁺ 51 2 u))
      (A.R.word-agrees 51 (10 ∷ 2 ∷ []) u) tt

    read84 : fst χv (SqRed⁺ 55 8 (SqRed⁺ 51 4 u)) ≡ false
    read84 = direct 0 (8 ∷ 4 ∷ []) (SqRed⁺ 55 8 (SqRed⁺ 51 4 u))
      (A.R.word-agrees 51 (8 ∷ 4 ∷ []) u) tt

    read921 : fst χv (SqRed⁺ 54 9 (SqRed⁺ 52 2 (SqRed⁺ 51 1 u))) ≡ false
    read921 = direct 0 (9 ∷ 2 ∷ 1 ∷ []) (SqRed⁺ 54 9 (SqRed⁺ 52 2 (SqRed⁺ 51 1 u)))
      (A.R.word-agrees 51 (9 ∷ 2 ∷ 1 ∷ []) u) tt

    read93 : fst χv (SqRed⁺ 54 9 (SqRed⁺ 51 3 u)) ≡ false
    read93 = direct 0 (9 ∷ 3 ∷ []) (SqRed⁺ 54 9 (SqRed⁺ 51 3 u))
      (A.R.word-agrees 51 (9 ∷ 3 ∷ []) u) tt

    read111 : fst χv (SqRed⁺ 52 11 (SqRed⁺ 51 1 u)) ≡ false
    read111 = direct 0 (11 ∷ 1 ∷ []) (SqRed⁺ 52 11 (SqRed⁺ 51 1 u))
      (A.R.word-agrees 51 (11 ∷ 1 ∷ []) u) tt

    read12 : fst χv (SqRed⁺ 51 12 u) ≡ false
    read12 = direct 0 (12 ∷ []) (SqRed⁺ 51 12 u)
      (A.R.word-agrees 51 (12 ∷ []) u) tt

    read8 : fst χv′ (SqRed⁺ 51 8 u) ≡ true
    read8 = direct 7 (4 ∷ 8 ∷ []) (SqRed⁺ 59 4 (SqRed⁺ 51 8 u))
      (A.R.word-agrees 51 (4 ∷ 8 ∷ []) u) tt

    read62 : fst χv′ (SqRed⁺ 53 6 (SqRed⁺ 51 2 u)) ≡ false
    read62 = direct 7 (4 ∷ 6 ∷ 2 ∷ []) (SqRed⁺ 59 4 (SqRed⁺ 53 6 (SqRed⁺ 51 2 u)))
      (A.R.word-agrees 51 (4 ∷ 6 ∷ 2 ∷ []) u) tt

    read512 : fst χv′ (SqRed⁺ 54 5 (SqRed⁺ 53 1 (SqRed⁺ 51 2 u))) ≡ false
    read512 = direct 7 (4 ∷ 5 ∷ 1 ∷ 2 ∷ []) (SqRed⁺ 59 4 (SqRed⁺ 54 5 (SqRed⁺ 53 1 (SqRed⁺ 51 2 u))))
      (A.R.word-agrees 51 (4 ∷ 5 ∷ 1 ∷ 2 ∷ []) u) tt

    read422 : fst χv′ (SqRed⁺ 55 4 (SqRed⁺ 53 2 (SqRed⁺ 51 2 u))) ≡ true
    read422 = direct 7 (4 ∷ 4 ∷ 2 ∷ 2 ∷ []) (SqRed⁺ 59 4 (SqRed⁺ 55 4 (SqRed⁺ 53 2 (SqRed⁺ 51 2 u))))
      (A.R.word-agrees 51 (4 ∷ 4 ∷ 2 ∷ 2 ∷ []) u) tt

    read431 : fst χv′ (SqRed⁺ 55 4 (SqRed⁺ 52 3 (SqRed⁺ 51 1 u))) ≡ true
    read431 = direct 7 (4 ∷ 4 ∷ 3 ∷ 1 ∷ []) (SqRed⁺ 59 4 (SqRed⁺ 55 4 (SqRed⁺ 52 3 (SqRed⁺ 51 1 u))))
      (A.R.word-agrees 51 (4 ∷ 4 ∷ 3 ∷ 1 ∷ []) u) tt

    read5111 : fst χv′ (SqRed⁺ 54 5 (SqRed⁺ 53 1 (SqRed⁺ 52 1 (SqRed⁺ 51 1 u)))) ≡ false
    read5111 = direct 7 (4 ∷ 5 ∷ 1 ∷ 1 ∷ 1 ∷ []) (SqRed⁺ 59 4 (SqRed⁺ 54 5 (SqRed⁺ 53 1 (SqRed⁺ 52 1 (SqRed⁺ 51 1 u)))))
      (A.R.word-agrees 51 (4 ∷ 5 ∷ 1 ∷ 1 ∷ 1 ∷ []) u) tt

    read521 : fst χv′ (SqRed⁺ 54 5 (SqRed⁺ 52 2 (SqRed⁺ 51 1 u))) ≡ true
    read521 = direct 7 (4 ∷ 5 ∷ 2 ∷ 1 ∷ []) (SqRed⁺ 59 4 (SqRed⁺ 54 5 (SqRed⁺ 52 2 (SqRed⁺ 51 1 u))))
      (A.R.word-agrees 51 (4 ∷ 5 ∷ 2 ∷ 1 ∷ []) u) tt

    read71 : fst χv′ (SqRed⁺ 52 7 (SqRed⁺ 51 1 u)) ≡ false
    read71 = direct 7 (4 ∷ 7 ∷ 1 ∷ []) (SqRed⁺ 59 4 (SqRed⁺ 52 7 (SqRed⁺ 51 1 u)))
      (A.R.word-agrees 51 (4 ∷ 7 ∷ 1 ∷ []) u) tt

    unique : W.Basis.Generate → (χ : W.Test) →
      fst χ (SqRed⁺ 55 8 (SqRed⁺ 52 3 (SqRed⁺ 51 1 u))) ≡ true →
      fst χ (SqRed⁺ 53 10 (SqRed⁺ 51 2 u)) ≡ true →
      fst χ (SqRed⁺ 55 8 (SqRed⁺ 51 4 u)) ≡ false →
      fst χ (SqRed⁺ 54 9 (SqRed⁺ 52 2 (SqRed⁺ 51 1 u))) ≡ false →
      fst χ (SqRed⁺ 54 9 (SqRed⁺ 51 3 u)) ≡ false →
      fst χ (SqRed⁺ 52 11 (SqRed⁺ 51 1 u)) ≡ false →
      fst χ (SqRed⁺ 51 12 u) ≡ false →
      (x : fst (H X 63)) → fst χ x ≡ fst χv x
    unique gen χ p831 p102 p84 p921 p93 p111 p12 = W.unique gen χ χv
      (apply (8 ∷ 3 ∷ 1 ∷ []) (SqRed⁺ 55 8 (SqRed⁺ 52 3 (SqRed⁺ 51 1 u)))
         (A.R.word-agrees 51 (8 ∷ 3 ∷ 1 ∷ []) u) (p831 ∙ sym read831) ,
       apply (8 ∷ 4 ∷ []) (SqRed⁺ 55 8 (SqRed⁺ 51 4 u))
         (A.R.word-agrees 51 (8 ∷ 4 ∷ []) u) (p84 ∙ sym read84) ,
       apply (9 ∷ 2 ∷ 1 ∷ []) (SqRed⁺ 54 9 (SqRed⁺ 52 2 (SqRed⁺ 51 1 u)))
         (A.R.word-agrees 51 (9 ∷ 2 ∷ 1 ∷ []) u) (p921 ∙ sym read921) ,
       apply (9 ∷ 3 ∷ []) (SqRed⁺ 54 9 (SqRed⁺ 51 3 u))
         (A.R.word-agrees 51 (9 ∷ 3 ∷ []) u) (p93 ∙ sym read93) ,
       apply (10 ∷ 2 ∷ []) (SqRed⁺ 53 10 (SqRed⁺ 51 2 u))
         (A.R.word-agrees 51 (10 ∷ 2 ∷ []) u) (p102 ∙ sym read102) ,
       apply (11 ∷ 1 ∷ []) (SqRed⁺ 52 11 (SqRed⁺ 51 1 u))
         (A.R.word-agrees 51 (11 ∷ 1 ∷ []) u) (p111 ∙ sym read111) ,
       apply (12 ∷ []) (SqRed⁺ 51 12 u)
         (A.R.word-agrees 51 (12 ∷ []) u) (p12 ∙ sym read12) ,
       tt)
      where
      apply : (w : Word) (x : fst (H X 63)) → fst (A.R.embed 63) x ≡ W.R.value w →
        fst χ x ≡ fst χv x → W.read χ w ≡ W.read χv w
      apply w x e p = let q = cong (fst (A.project 62)) (sym e) ∙ A.retract 62 x in
        cong (fst χ) q ∙ p ∙ sym (cong (fst χv) q)

    first : P.Basis.Generate → (x : fst (H X 62)) → fst χv (SqRed⁺ 62 1 x) ≡ false
    first gen = P.zero-on gen (compGroupHom (SqRed⁺Hom {A = X} 62 1) χv)
      (apply (7 ∷ 3 ∷ 1 ∷ []) refl tt refl ,
       apply (8 ∷ 2 ∷ 1 ∷ []) refl tt refl ,
       apply (8 ∷ 3 ∷ []) refl tt refl ,
       apply (9 ∷ 2 ∷ []) refl tt refl ,
       apply (10 ∷ 1 ∷ []) refl tt refl ,
       apply (11 ∷ []) refl tt refl , tt)
      where
      apply : (w : Word) → output 51 w ≡ 62 → accepted 3 (1 ∷ w) → bit 3 (1 ∷ w) ≡ false →
        fst χv (SqRed⁺ 62 1 (P.point w)) ≡ false
      apply w d g b = direct 3 (1 ∷ w) (SqRed⁺ 62 1 (P.point w))
        (A.R.square 62 1 (P.point w) ∙ cong (fst (A.T.Sq 1)) (A.evaluate 61 51 w u d)) g ∙ b

  private
    module V = AbGroupStr (snd (H X 63))
    sq = SqRed⁺Hom {A = X}
    f = compGroupHom (sq 54 1) (compGroupHom (sq 55 2) (sq 57 6))
    g = compGroupHom (sq 54 1) (sq 55 8)
    d = addGroupHom (H X 54) (H X 63) f g
    q = compGroupHom (sq 53 1) (sq 54 5)

    abstract
      after : (w : Word) (x : fst (H X 54)) → fst (A.R.embed 54) x ≡ W.R.value w →
        accepted 6 (6 ∷ 2 ∷ 1 ∷ w) → accepted 6 (8 ∷ 1 ∷ w) →
        bit 6 (6 ∷ 2 ∷ 1 ∷ w) B.+ bit 6 (8 ∷ 1 ∷ w) ≡ false →
        fst χv (fst d x) ≡ false
      after w x h i j t = pres· (snd χv) (fst f x) (fst g x)
        ∙ cong₂ B._+_
          (direct 6 (6 ∷ 2 ∷ 1 ∷ w) (fst f x)
            (A.R.square 57 6 (SqRed⁺ 55 2 (SqRed⁺ 54 1 x))
              ∙ cong (fst (A.T.Sq 6)) (A.R.square 55 2 (SqRed⁺ 54 1 x)
                ∙ cong (fst (A.T.Sq 2)) step)) i)
          (direct 6 (8 ∷ 1 ∷ w) (fst g x)
            (A.R.square 55 8 (SqRed⁺ 54 1 x) ∙ cong (fst (A.T.Sq 8)) step) j)
        ∙ t
        where
        step : fst (A.R.embed 55) (SqRed⁺ 54 1 x) ≡ W.R.value (1 ∷ w)
        step = A.R.square 54 1 x ∙ cong (fst (A.T.Sq 1)) h

  abstract
    second : Q.Basis.Generate → (x : fst (H X 54)) →
      fst χv (SqRed⁺ 57 6 (SqRed⁺ 55 2 (SqRed⁺ 54 1 x)) V.+ SqRed⁺ 55 8 (SqRed⁺ 54 1 x)) ≡ false
    second gen = Q.zero-on gen (compGroupHom d χv)
      (after (2 ∷ 1 ∷ []) (Q.point (2 ∷ 1 ∷ []))
         (A.evaluate 53 51 (2 ∷ 1 ∷ []) u refl) tt tt refl ,
       after (3 ∷ []) (Q.point (3 ∷ []))
         (A.evaluate 53 51 (3 ∷ []) u refl) tt tt refl ,
       tt)

    fifth : L.Basis.Generate → (x : fst (H X 53)) →
      fst χv′ (SqRed⁺ 54 5 (SqRed⁺ 53 1 x)) ≡ false
    fifth gen = L.zero-on gen (compGroupHom q χv′)
      (cong (fst (compGroupHom q χv′))
        (sym (L.on-point (2 ∷ []) refl) ∙ transportRefl (SqRed⁺ 51 2 u)) ∙ read512 , tt)
