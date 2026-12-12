{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.TwoRims where

open import Cubical.Foundations.Prelude

private
  module RimRunFour where
    -- If the fourth rim vanishes on η², all of π₇(S³) is killed by
    -- precomposition with η₇. Detect on the ordered-pair James map.
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.GroupoidLaws using (rUnit)
    open import Cubical.Data.Sigma using (ΣPathP; _×_)
    open import Cubical.Data.Sum.Base using (inl; inr)
    open import Cubical.HITs.Sn using (S₊∙)
    import Cubical.HITs.SetTruncation as ST
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Homotopy.Group.Base
    open import Cubical.Algebra.Group.Morphisms
    open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; isInjective→isMono)
    open import StemSeven.SquareTests using (η²; Four; Five)
    open import StemSeven.LowerRims using (module B)
    open import StemSeven.JamesFibre using (Map; Chart)
    open import StemSeven.JamesCorrection using (precompose)
    open import StemSeven.RimRunQuaternion using (pre)
    open import StemSeven.RimRunDetect public using (NonzeroCube)
    open import StemSeven.RimRunDetect using (killed→zero)
    import StemSeven.JamesEta as Eta
    import StemSeven.RimRunQuaternion as R
    import StemSeven.RimRunFive as F

    module On (q : Map) (s : Chart q) (boundary : Eta.On.BoundaryTest q) where
      private
        module H = R.On q s
        module V = H.V
        module U = H.U
        open IsGroupHom

        abstract
          stops : isInKer B.column ST.∣ η² ∣₂ → H.product ≡ 1π' 8
          stops p = U.injective H.product
            (cong (fst U.∂) (sym H.column ∙ p) ∙ pres1 (snd U.∂))

          all : H.product ≡ 1π' 8 → (x : π' 7 (S₊∙ 3)) → pre x ≡ 1π' 8
          all p x = T.rec (ST.squash₂ _ _)
            (λ { (inl r) → cong pre (V.injective x r)
                ∙ cong ST.∣_∣₂ (ΣPathP (refl , sym (rUnit refl)))
               ; (inr r) → cong pre (isInjective→isMono (compGroupHom V.E V.∂)
                  V.injective {x = x} {y = precompose H.a}
                  (r ∙ cong (fst V.∂) H.M.correction)) ∙ p })
            (boundary (fst V.E x))

      abstract
        four : NonzeroCube → Four
        four nz p = nz (killed→zero (λ x → all (stops p) (precompose x)))

        both : NonzeroCube → Four × Five
        both nz = four nz , F.On.five q s boundary (four nz)

private
  module EtaSequence where
    open import Cubical.Foundations.Pointed using (_→∙_)
    open import Cubical.Foundations.Equiv using (idEquiv)
    open import Cubical.Foundations.Isomorphism using (isoToEquiv; iso; compIso)
    open import Cubical.Data.Nat.Order using (≤-refl; isProp≤; <→≢)
    open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
    open import Cubical.HITs.Susp.Base using (north)
    open import Cubical.HITs.Pushout.Base using (cofib∙)
    import Cubical.HITs.PropositionalTruncation as PT
    open import Cubical.Homotopy.Hopf using (module S¹Hopf)
    open S¹Hopf using (TotalHopf→JoinS¹S¹; JoinS¹S¹→TotalHopf;
      JoinS¹S¹→TotalHopf→JoinS¹S¹; TotalHopf→JoinS¹S¹→TotalHopf)
    open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
    import HopfInvariantOne.Geometry.Mod2SphereThom as Thom
    import HopfInvariantOne.Geometry.IteratedTopSquare as Iter
    import HopfInvariantOne.Geometry.SuspendedSqWitness as SqW
    import StemSeven.TopWitness as Top

    private
      module H = Thom.SphereFamily 0 2 (<→≢ (0 , refl)) north S¹Hopf.HopfSuspS¹
        (idEquiv (S₊ 1)) (isoToEquiv (compIso (iso TotalHopf→JoinS¹S¹ JoinS¹S¹→TotalHopf
           JoinS¹S¹→TotalHopf→JoinS¹S¹ TotalHopf→JoinS¹S¹→TotalHopf) (IsoSphereJoin 1 1)))
      module S = Iter.SphereMap 2 1 H.projection

      abstract
        base : SqW.Witness (cofib∙ H.projection) 2 2 ≤-refl
        base = Top.On.witness (cofib∙ H.projection) 1 PT.∣ H.classes ∣₁

      module D = S.Square 2 2 ≤-refl base

    open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
    open import SuspendedEtaChain using (η₅)
    open import StemSeven.JamesEta using (η₆; η₇)
    open import Cubical.Data.Nat using (ℕ; suc; _+_)

    open import Cubical.HITs.Susp.Base using (suspFun; south; merid)
    open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
    private
      iter : (m : ℕ) → S₊∙ (3 + m) →∙ S₊∙ (2 + m)
      iter 0 = HopfMap
      iter (suc m) = suspMap (2 + m) (iter m)
      usual : (m : ℕ) → suspFun (fst (iter m)) ≡ fst (iter (suc m))
      usual m k north = north
      usual m k south = merid north (~ k)
      usual m k (merid a i) = compPath-filler (merid (fst (iter m) a)) (sym (merid north)) k i
      std : (m : ℕ) → S₊ (3 + m) → S₊ (2 + m)
      std 0 = H.projection
      std (suc m) = suspFun (std m)
      abstract
        compare : (m : ℕ) → std m ≡ fst (iter m)
        compare 0 = refl
        compare (suc m) = cong suspFun (compare m) ∙ usual m

    eta : (m : ℕ) → S₊∙ (6 + m) →∙ S₊∙ (5 + m)
    eta m = iter (3 + m)

    abstract
      sq20 : SqW.Witness (cofib∙ (fst (eta 15))) 20 2 (18 , refl)
      sq20 = subst (λ f → SqW.Witness (cofib∙ f) 20 2 (18 , refl)) (compare 18)
        (subst (SqW.Witness (cofib∙ (S.iter 18)) 20 2)
          (isProp≤ (D.bound 18) (18 , refl)) (D.persists 18))
      sq21 : SqW.Witness (cofib∙ (fst (eta 16))) 21 2 (19 , refl)
      sq21 = subst (λ f → SqW.Witness (cofib∙ f) 21 2 (19 , refl)) (compare 19)
        (subst (SqW.Witness (cofib∙ (S.iter 19)) 21 2)
          (isProp≤ (D.bound 19) (19 , refl)) (D.persists 19))
      sq22 : SqW.Witness (cofib∙ (fst (eta 17))) 22 2 (20 , refl)
      sq22 = subst (λ f → SqW.Witness (cofib∙ f) 22 2 (20 , refl)) (compare 20)
        (subst (SqW.Witness (cofib∙ (S.iter 20)) 22 2)
          (isProp≤ (D.bound 20) (20 , refl)) (D.persists 20))

private
  module EtaCubed where
    -- Realize the three consecutive Sq² tests on the actual Hopf maps.
    -- Nonvanishing at dimension twenty descends along suspension, without
    -- any claim of injectivity of suspension.
    open import Cubical.Foundations.Pointed
    open import Cubical.Data.Nat using (ℕ; suc; _+_)
    open import Cubical.Data.Empty using (isProp⊥)
    open import Cubical.Relation.Nullary using (¬_)
    open import Cubical.HITs.Sn using (S₊∙)
    import Cubical.HITs.SetTruncation as ST
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Homotopy.Group.Base using (1π')
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
    open import HopfLiftDesuspension using (suspend-composite-at)
    import StemThree.LowFirstStage as First
    import StemThree.LowSecondStage as Second
    import StemThree.LowSpan24 as Span
    open EtaSequence using (eta; sq20; sq21; sq22)
    import StemSeven.EtaCube as D
    open import StemSeven.RimRunDetect using (NonzeroCube)

    cube : (n : ℕ) → S₊∙ (8 + n) →∙ S₊∙ (5 + n)
    cube n = eta n ∘∙ (eta (suc n) ∘∙ eta (suc (suc n)))

    private
      abstract
        step : (n : ℕ) → suspMap (7 + n) (cube n) ≡ cube (suc n)
        step n = suspend-composite-at (5 + n) (7 + n) (eta n) (eta (suc n) ∘∙ eta (suc (suc n)))
          ∙ cong (eta (suc n) ∘∙_) (suspend-composite-at (6 + n) (7 + n) (eta (suc n)) (eta (suc (suc n))))

        up : (n : ℕ) → ST.∣ cube 0 ∣₂ ≡ 1π' 8 → ST.∣ cube n ∣₂ ≡ 1π' (8 + n)
        up 0 p = p
        up (suc n) p = cong ST.∣_∣₂ (sym (step n))
          ∙ cong (fst (suspMapπ'Hom {A = S₊∙ (5 + n)} (7 + n))) (up n p)
            ∙ IsGroupHom.pres1 (snd (suspMapπ'Hom {A = S₊∙ (5 + n)} (7 + n)))

    abstract
      high : ¬ (ST.∣ cube 15 ∣₂ ≡ 1π' 23)
      high p = T.rec isProp⊥ (λ r → T.rec isProp⊥ (λ s →
        D.At.nonzero (eta 15) (eta 16) (eta 17) sq20 sq21 sq22 r s (Span.At.span r) p)
        (Second.At.exists r)) First.exists

      nonzero : NonzeroCube
      nonzero p = high (up 15 p)

-- The two small nonvanishing tests are closed without any new input.
open import Cubical.Data.Sigma using (_×_)
open import StemSeven.FourthStem using (q; chart; eta-onto)
open import StemSeven.ThirdPrimary using (covers)
open import StemSeven.SquareTests using (Four; Five)
open RimRunFour using (module On; NonzeroCube)
open EtaCubed using (nonzero)
import StemSeven.TripleBoundary as B

abstract
  eta-cube : NonzeroCube
  eta-cube = nonzero

  rims : Four × Five
  rims = On.both q chart (B.On.boundary q chart covers eta-onto) eta-cube

  four : Four
  four = fst rims

  five : Five
  five = snd rims
