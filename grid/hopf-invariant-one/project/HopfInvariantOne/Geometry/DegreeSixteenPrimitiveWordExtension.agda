{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.DegreeSixteenPrimitiveWordExtension where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isOfHLevelPath'; isPropΠ; isSetΠ)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; +-zero; +-comm)
open import Cubical.Data.Nat.Order using (_≤_; _<_; splitℕ-≤; ≤SumLeft; ≤SumRight; ≤-trans; suc-≤-suc)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Bool using (true; false)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; trivGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM; isConnectedEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr; coHomFun∙; 0ₕ∙)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.FiniteEMConnectivity using (connected-type-≤)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom)
open import HopfInvariantOne.Geometry.SteenrodExpressionEvaluation using (module DegreeTransport)
open import HopfInvariantOne.Geometry.CupSuspensionEquivalence using (reduced-degree-map)
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
import HopfInvariantOne.Geometry.SphereFundamentalCross as Top
import HopfInvariantOne.Geometry.EMModTwoEndomorphisms as End
import HopfInvariantOne.Geometry.StableSyntheticCohomologyOperations as Stable
import HopfInvariantOne.Geometry.SphereAugmentationPrimitive as Primitive
import HopfInvariantOne.Algebra.BinaryBasisHomEquality as Equality
import HopfInvariantOne.Serre.ConnectedLifting as CL

K = EM∙ ℤ/2 60
private
  module I = Sphere.Initial 59 using (fundamental)
  module P = Primitive.On I.fundamental 74
  module F₂ = AbGroupStr (ℤ/2 .snd)
  below : (l : ℕ) → l < 60 → (x : coHomRed l ℤ/2 K) → x ≡ 0ₕ∙ l
  below l small = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM l) (funExt
    (Iso.inv (CL.Sections.evaluation-iso K (suc l) (connected-type-≤ (2 + l) 61 (suc-≤-suc small) (isConnectedEM {G' = ℤ/2} 60))
      (λ x → f .fst x ≡ pt (EM∙ ℤ/2 l)) (λ x → isOfHLevelPath' (suc l) (hLevelEM ℤ/2 l) _ _)) (f .snd))))
  bottom : (x : coHomRed 60 ℤ/2 K) → coHomFun∙ 60 I.fundamental x ≡ 0ₕ∙ 60 → x ≡ 0ₕ∙ 60
  bottom = ST.elim (λ _ → isSetΠ λ _ → isProp→isSet (ST.squash₂ _ _)) λ f → classify f (End.classify 60 f)
    where
    classify : ∀ f → (Σ[ b ∈ Cubical.Data.Bool.Bool ] End.branch K b ≡ f) →
      coHomFun∙ 60 I.fundamental ST.∣ f ∣₂ ≡ 0ₕ∙ 60 → ST.∣ f ∣₂ ≡ 0ₕ∙ 60
    classify f (false , e) _ = cong ST.∣_∣₂ (sym e)
    classify f (true , e) k = Empty.rec (Top.Top.nonzero 60
      (cong ST.∣_∣₂ (sym (∘∙-idʳ I.fundamental)) ∙ cong (coHomFun∙ 60 I.fundamental) (cong ST.∣_∣₂ e) ∙ k))

module From (v : AbGroupHom (coHomRedGr 76 ℤ/2 K) ℤ/2) where
  module S (j : ℕ) (small : suc j < 60) = Stable.At 59 (suc j) small using (Word; word; reduced; reduced-word)
  module At (l i : ℕ) (p : l + suc i ≡ 76) where
    functional : AbGroupHom (coHomRedGr l ℤ/2 K) ℤ/2
    functional = compGroupHom (SqRed⁺Hom l (suc i)) (compGroupHom (DegreeTransport.degree-hom {X = K} p) v)
  KillsWords = (j i : ℕ) (small : suc j < 60) (p : (60 + suc j) + suc i ≡ 76) (w : S.Word j small) →
    At.functional (60 + suc j) i p .fst (S.word j small w) ≡ F₂.0g
  module Given (zero-word : KillsWords) where
    private
      positive : (j i : ℕ) (p : (60 + suc j) + suc i ≡ 76) →
        (x : coHomRed (60 + suc j) ℤ/2 K) → At.functional (60 + suc j) i p .fst x ≡ F₂.0g
      positive j i p = Equality.At.agree _ _ ℤ/2 (S.reduced j small) (S.word j small) (S.reduced-word j small)
        (At.functional (60 + suc j) i p) trivGroupHom (zero-word j i small p)
        where
        b : 60 + suc j ≤ 76
        b = subst (60 + suc j ≤_) p ≤SumLeft
        small : suc j < 60
        small = ≤-trans (suc-≤-suc (Cubical.Data.Nat.Order.≤-+-cancelˡ {k = 60} {n = 16} b)) (43 , refl)
      at : (l i : ℕ) (p : l + suc i ≡ 76) (x : P.AugmentationIdeal l) → At.functional l i p .fst (x .fst) ≡ F₂.0g
      at l i p x with splitℕ-≤ 60 l
      ... | inr low = cong (At.functional l i p .fst) (below l low (x .fst)) ∙ IsGroupHom.pres1 (At.functional l i p .snd)
      ... | inl (j , eq) = subst (λ n → (r : n + suc i ≡ 76) (y : P.AugmentationIdeal n) →
        At.functional n i r .fst (y .fst) ≡ F₂.0g) (+-comm 60 j ∙ eq) (step j) p x
        where
        step : (t : ℕ) (r : (60 + t) + suc i ≡ 76) (y : P.AugmentationIdeal (60 + t)) →
          At.functional (60 + t) i r .fst (y .fst) ≡ F₂.0g
        step zero r (y , z) = cong (At.functional 60 i r .fst) (bottom y z) ∙ IsGroupHom.pres1 (At.functional 60 i r .snd)
        step (suc t) r y = positive t i r (y .fst)
    form : P.Forms .fst
    form .fst = v
    form .snd = funExt λ { (d , i , p , x) → at (suc d) i (cong suc p) x }
