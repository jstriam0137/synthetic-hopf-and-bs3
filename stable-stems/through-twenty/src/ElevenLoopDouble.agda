{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ElevenLoopDouble where

-- A map from ΩJ₂(S¹¹) back to ΩS¹¹ doubling the bottom sphere
-- must act nontrivially in degree 22. Its coefficient on the integral
-- rim is forced, independently of the correction through S²⁰.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.GroupoidLaws using (rCancel)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (toSuspPointed)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import TwelfthLoopDescent using (Source; Target; inclusion)
open import ElevenLoopRim
open import LoopCorrection using (Z; test; extension; factor)
open import LoopExtension using (module R)
open LoopExtension.Geometry using (f)
open import LoopResidual using (post; plus; add)
import ElevenLoopTests as Test
import LoopRimTransfer
import LoopRimObstruction
import StemSeven.EtaPre as Pre
open ST using (∣_∣₂)

s = toSuspPointed (S₊∙ 10)
A₁₀ = π'Gr 9 Source
H = G →∙ Source
Double : H → Type₀
Double h = fst (π'∘∙Hom 9 h) ∣ f ∘∙ s ∣₂ ≡ pos 2 ℤ[ A₁₀ ]· ∣ s ∣₂
Zero : H → Type₀
Zero h = (x : π' 22 G) → isInKer (π'∘∙Hom 21 h) x

private
  module Over (a : Target →∙ Z) (t : a ∘∙ inclusion ≡ test) where
    v = a ∘∙ read
    path : v ∘∙ f ≡ test
    path = ∘∙-assoc a read f ∙ cong (a ∘∙_) triangle ∙ t
    module C = LoopRimObstruction.At f connected r v test path (η 17)

    abstract
      adjust : isSurjective (π'∘∙Hom 21 test) →
        (y : fst Test.Y) → T.∥ Σ[ x ∈ fst Test.K ] fst C.observe (fst C.U.i x) ≡ y ∥₁
      adjust onto y = T.map (λ { (x , q) → x ,
        sym (post 21 v f x) ∙ cong (λ z → fst (π'∘∙Hom 21 z) x) path ∙ q }) (onto y)

    module With (h : H) (double : Double h) where
      module P = LoopRimTransfer.On f connected r h v test path
      private
        X = π'Gr 9 (Ω Y)
        module X = GroupStr (snd X)
        lift₀ = f ∘∙ s
        map = π'∘∙Hom 9 r
        incl = π'∘∙Hom 9 f

        abstract
          equal : ∣ plus r r ∘∙ lift₀ ∣₂ ≡ ∣ P.via ∘∙ lift₀ ∣₂
          equal = add 9 r r ∣ lift₀ ∣₂
            ∙ cong (fst map ∣ lift₀ ∣₂ X.·_) (sym (X.·IdR (fst map ∣ lift₀ ∣₂)))
            ∙ sym (homPresℤ· map ∣ lift₀ ∣₂ (pos 2))
            ∙ cong (fst map) (sym (homPresℤ· incl ∣ s ∣₂ (pos 2))
              ∙ cong (fst incl) (sym double) ∙ sym (post 9 f h ∣ lift₀ ∣₂))
            ∙ sym (post 9 r (f ∘∙ h) ∣ lift₀ ∣₂)

          nullity : plus r r ∘∙ lift₀ ≡ P.via ∘∙ lift₀ →
            (P.first ∘∙ f) ∘∙ s ≡ const∙ _ _
          nullity p = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ x →
            cong (λ v → fst v x ∙ sym (fst (P.via ∘∙ lift₀) x)) p ∙ rCancel _)

      abstract
        correct : T.∥ Σ[ j ∈ (Z →∙ Ω Y) ] j ∘∙ test ≡ P.first ∘∙ f ∥₁
        correct = T.map (λ p → factor level (P.first ∘∙ f) (nullity p))
          (Iso.fun ST.PathIdTrunc₀Iso equal)

    abstract
      force : ∣ R.W.w ∘∙ η 18 ∣₂ ≡ 1π' 22 →
        ((x : π' 22 (S₊∙ 11)) → isInKer (Pre.With.At.by (η 18) (S₊∙ 11)) x) →
        ¬ ((x : π' 23 (S₊∙ 12)) → isInKer (Pre.With.At.by (η 19) (S₊∙ 12)) x) →
        ((x : fst Test.V) → pos 2 ℤ[ Test.V ]· x ≡ 1π' 24) →
        isSurjective (π'∘∙Hom 21 test) →
        (h : H) → Double h → ¬ Zero h
      force dead low high exp onto h d t = T.rec Empty.isProp⊥ (λ { (j , e) →
        C.Given.nonzero equivalence injective Test.small (Test.exponent exp) (adjust onto)
          u span cancel live twice (null dead) (prior low) (Test.live high) h j e t })
        (With.correct h d)

abstract
  nonzero : ∣ R.W.w ∘∙ η 18 ∣₂ ≡ 1π' 22 →
    ((x : π' 22 (S₊∙ 11)) → isInKer (Pre.With.At.by (η 18) (S₊∙ 11)) x) →
    ¬ ((x : π' 23 (S₊∙ 12)) → isInKer (Pre.With.At.by (η 19) (S₊∙ 12)) x) →
    ((x : fst Test.V) → pos 2 ℤ[ Test.V ]· x ≡ 1π' 24) →
    isSurjective (π'∘∙Hom 21 test) →
    (h : H) → Double h → ¬ Zero h
  nonzero dead low high exp onto h d z = T.rec Empty.isProp⊥ (λ { (a , t) →
    Over.force a t dead low high exp onto h d z }) extension
