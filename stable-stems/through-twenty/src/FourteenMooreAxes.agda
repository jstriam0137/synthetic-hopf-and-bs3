{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FourteenMooreAxes where

-- The third-stage lift of twice the Hopf square can be chosen
-- of order two by changing its κ-coordinate. Four times the
-- κ-coordinate lifts to the sixth stage and projects to zero
-- already on the third stage.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Foundations.HLevels using (isPropΠ)
import Cubical.Data.Empty
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (snotz)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import BinaryTowerLES using (V; module Op)
open import IndexTwoImage using (Wide)
open import StableTower
open import StableProfiles using (P1; P2; P3; P5)
open import KappaNuSphere using (module F)
open import KappaNuStable using (odd; two)
import StableTimeline
import FourteenDepth
import FourteenDoubles
import FifteenStart
import BinaryAxisAdjustment
import BinaryCoordinate
import SmallKernel
import AdamsDoubleReadout as Read
open ST using (∣_∣₂)
open IsGroupHom

private
  B = V 59 (S₊∙ 46)
  module J = GroupStr (snd B)
  abstract
    rank : Wide B
    rank = fst e ((1 , tt) , (0 , tt)) , fst e ((0 , tt) , (1 , tt)) ,
      (λ p → snotz (cong (λ i → fst (fst i)) (inj (p ∙ sym z)))) ,
      (λ p → snotz (cong (λ i → fst (snd i)) (inj (p ∙ sym z)))) ,
      (λ p → snotz (cong (λ i → fst (fst i)) (inj p)))
      where
      open import EighthClassification using (Klein)
      e : fst Klein Cubical.Foundations.Equiv.≃ fst B
      e = fst F.equivalence
      z : fst e (Op.1g Klein) ≡ J.1g
      z = IsGroupHom.pres1 (snd F.equivalence)
      inj : {x y : fst Klein} → fst e x ≡ fst e y → x ≡ y
      inj {x} {y} p = sym (retEq e x) ∙ cong (invEq e) p ∙ retEq e y

module Over (t : T₁₂) where
  open StableTimeline.Over t using
    (module D₀; X₁; o₁; module B₁; module D₁; X₂; o₂; module B₂; module D₂; X₃; o₃; module B₃;
     module D₃; X₄; module B₄; X₅; o₅; module B₅; module D₅; X₆; module From)
  open FourteenDoubles.Over t using
    (a₃; a₅; a₆; module L₃; module L₅; invisible₃; hit₂; step₂; step₄; step₅)
  module A = Read.At 58 using (S; Reads)
  module H = FourteenDepth.Over t odd using (f₂; f₄; hit)
  module D = FourteenDepth.Over.Rank t odd two rank using (two; invisible; reach)
  module W = FifteenStart.Over.Given t odd two rank using (injects; lifts)
  module N₃ = BinaryCoordinate.Positive 58 P3 42 X₃ o₃ (o₃ (5 , tt)) (D₃.null (5 , tt)) using (next)
  module N₅ = BinaryCoordinate.Positive 58 P5 40 X₅ o₅ (o₅ (3 , tt)) (D₅.null (3 , tt)) using (next)
  module U = Op (V 59 X₃) using (twice; 1g)
  p₁ = B₁.proj 59
  p₂ = B₂.proj 59
  p₃ = B₃.proj 59
  p₄ = B₄.proj 59
  p₅ = B₅.proj 59
  p = B₃.S.projection ∘∙ (B₄.S.projection ∘∙ B₅.S.projection)
  Early = Σ[ v ∈ (S₊∙ 60 →∙ X₃) ] A.Reads v a₃ × (U.twice ∣ v ∣₂ ≡ U.1g)
  Late = Σ[ v ∈ (S₊∙ 60 →∙ X₆) ] A.Reads v a₆ × (∣ p ∘∙ v ∣₂ ≡ U.1g)
  private
    abstract
      small : SmallKernel.For.Small p₂
      small = SmallKernel.AtLayer.small 59 P2 43 X₂ o₂ (D₂.Single.cases (7 , tt) tt)

      few : SmallKernel.For.Small p₁
      few = SmallKernel.AtLayer.small 59 P1 44 X₁ o₁ (D₁.Single.cases (4 , tt) tt)

      bottom : (x : π' 60 X₂) → isInKer p₁ (Op.twice (V 59 X₂) x)
      bottom x = D₀.vacant 59 tt _ (pres· (snd H.f₂) x x ∙ two (fst H.f₂ x))

    module M = BinaryAxisAdjustment.Along (π'-comm 58 {A = X₃}) p₂ p₁ L₃.r
      small few (B₂.kernel 59) (B₁.kernel 59) invisible₃ using (module Given; Mark)

    module Given (u : A.S →∙ X₂) (x : A.S →∙ X₃) (live : A.Reads x a₃)
      (e : fst p₂ ∣ x ∣₂ ≡ Op.twice (V 59 X₂) ∣ u ∣₂)
      (y : A.S →∙ X₄) (z : A.S →∙ X₅) (nz : A.Reads z a₅)
      (h : fst p₄ ∣ z ∣₂ ≡ Op.twice (V 59 X₄) ∣ y ∣₂) where
      y′ = fst p₃ ∣ y ∣₂
      module L = M.Given ∣ x ∣₂ live (cong (fst p₁) e ∙ bottom ∣ u ∣₂)
        y′ (N₃.next ∣ y ∣₂) (cong (fst p₁) (pres· (snd p₂) y′ y′) ∙ bottom (fst p₂ y′))
        using (choose; four)

      abstract
        image : fst p₃ (fst p₄ ∣ z ∣₂) ≡ U.twice y′
        image = cong (fst p₃) h ∙ pres· (snd p₃) ∣ y ∣₂ ∣ y ∣₂

        nonzero : ¬ (U.twice y′ ≡ U.1g)
        nonzero q = T.rec Cubical.Data.Empty.isProp⊥ (λ { (v , d) →
          nz (cong (fst L₅.r) (isInjective→isMono p₄ W.injects {x = ∣ z ∣₂} {y = fst p₅ v} (sym d))
            ∙ N₅.next v) }) (W.lifts (fst p₄ ∣ z ∣₂) (image ∙ q))

        after : (v : A.S →∙ X₆) → fst p₅ ∣ v ∣₂ ≡ Op.twice (V 59 X₅) ∣ z ∣₂ → ∣ p ∘∙ v ∣₂ ≡ U.1g
        after v d = cong ∣_∣₂ (∘∙-assoc B₃.S.projection (B₄.S.projection ∘∙ B₅.S.projection) v
            ∙ cong (B₃.S.projection ∘∙_) (∘∙-assoc B₄.S.projection B₅.S.projection v))
          ∙ cong (fst p₃) (cong (fst p₄) d ∙ pres· (snd p₄) ∣ z ∣₂ ∣ z ∣₂)
          ∙ pres· (snd p₃) (fst p₄ ∣ z ∣₂) (fst p₄ ∣ z ∣₂) ∙ cong U.twice image ∙ L.four

        obtain : T.∥ Early × Late ∥₁
        obtain = T.rec2 T.squash₁ (λ a b → ST.elim
          {B = λ w → M.Mark w → T.∥ Early × Late ∥₁}
          (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁))
          (λ w t′ → T.∣ (w , t′) , fst a , fst (snd a) , after (fst a) (snd (snd a)) ∣₁) (fst b) (snd b))
          (step₅ z nz) (L.choose nonzero)

  abstract
    both : T.∥ Early × Late ∥₁
    both = T.rec2 T.squash₁ (λ { (u , a) (y , c) →
      T.rec2 T.squash₁ (λ { (x , b , e) (z , d , h) →
        Given.obtain u x b e y z d h }) (step₂ u a) (step₄ y c) })
      (hit₂ (From.onto₂ odd)) H.hit
