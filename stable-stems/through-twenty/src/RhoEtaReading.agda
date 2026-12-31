{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module RhoEtaReading where

-- The coextended η pairs with the extension of a sixth-stage
-- representative of 4κ. Its bracket reads the seventh filtration
-- line. Since 4κ has already vanished in stage three, this gives
-- the line as an actual right multiple of η there.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit using (tt)

private module MooreEtaReading where
  open import Cubical.Foundations.Pointed
  open import Cubical.Data.List using ([]; _∷_)
  open import Cubical.Data.Nat.Order using (<-+ˡ)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
  open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomHom∙)
  import HopfInvariantOne.Geometry.SteenrodConnecting as Sq
  open import SteenrodChains using (Chain; _#_)
  open import AdamsStage using (Spots; module State)
  open import AdamsTerms using (module At; H)
  open import FreeSteenrodLayer using (module Layer)
  open import StableProfiles using (P6; R7)
  import AdamsDoubleReadout as Read
  import RestrictRow
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.Relation.Nullary using (¬_)
  import HopfReader
  import MooreEtaCone
  import EvaluateLift
  import Toda
  open ST using (∣_∣₂)

  open IsGroupHom

  -- The first term in the row at (7,23) reads the three cells of
  -- the Moore extension. The other summands start below degree 60.
  private
    module E = Layer P6 39 using (module C; L; expression; fundamental; term)
    module R = RestrictRow.AtLayer P6 38 23 using (module On)
    head = 3 # (2 ∷ 1 ∷ [])
    tail : Chain → Chain
    tail [] = []
    tail (i ∷ l) = l

    abstract
      first : E.term 23 head ≡ Sq.SqRed⁺ 61 2 (Sq.SqRed⁺ 60 1 (E.fundamental 3))
      first = At.R.faithful E.L 63 _ _ (E.C.actual 23 head refl
        ∙ sym (At.R.word-agrees E.L 60 (2 ∷ 1 ∷ []) (E.fundamental 3)))

  open MooreEtaCone using (module C)

  module On (η : S₊∙ 61 →∙ S₊∙ 60) where
    module M = MooreEtaCone.At η using (Right; coextension; module Over)
    private
      abstract
        leading : (r : M.Right) (z : M.Over.A.Cofiber r →∙ E.L) →
          coHomFun∙ 63 z (E.expression 23 (R7 3)) ≡
            Sq.SqRed⁺ 61 2 (Sq.SqRed⁺ 60 1 (coHomFun∙ 60 z (E.fundamental 3)))
        leading r z = R.On.leading 20 (3 , refl) {M.Over.A.Cofiber r}
            (λ i j → M.Over.small r _ (<-+ˡ {k = 40} j)) z head (tail (R7 3)) tt
          ∙ cong (coHomFun∙ 63 z) first
          ∙ Sq.SqRed⁺-natural 61 2 z (Sq.SqRed⁺ 60 1 (E.fundamental 3))
          ∙ cong (Sq.SqRed⁺ 61 2) (Sq.SqRed⁺-natural 60 1 z (E.fundamental 3))

    module Given {X : Pointed₀} (o : Spots P6 39 X) (w : C.Cofiber →∙ X) where
      module A = State P6 39 X o using (module S)
      module V = EvaluateLift.At A.S.q using (module On; Boundary; Y; p)
      module K = Read.At 60 using (Reads)
      abstract
        reads : HopfReader.At.Detects 61 2 62 (suspMap 60 η) →
          (b : V.Y →∙ EM∙ ℤ/2 62) → V.Boundary 62 ∣ b ∣₂ (E.expression 23 (R7 3)) →
          (r : M.Right) (v : S₊∙ 62 →∙ V.Y) →
          V.p ∘∙ v ≡ w ∘∙ M.coextension r → Read.At.Reads 58 (w ∘∙ C.quotient) ∣ o (3 , tt) ∣₂ →
          K.Reads v ∣ b ∣₂
        reads sq b bd r v p nz = F.detects 62 ∣ b ∣₂ (E.expression 23 (R7 3)) bd
          (λ z → M.Over.detects r sq (coHomFun∙ 60 F.evaluate (E.fundamental 3))
            (λ a → nz (sym restrict ∙ a)) (sym (leading r F.evaluate) ∙ z))
          where
          module F = V.On (M.coextension r) w v p using (detects; evaluate; restrict; module B)
          restrict : coHomFun∙ 60 C.quotient (coHomFun∙ 60 F.B.quotient
            (coHomFun∙ 60 F.evaluate (E.fundamental 3))) ≡ ∣ o (3 , tt) ∘∙ (w ∘∙ C.quotient) ∣₂
          restrict = cong (coHomFun∙ 60 C.quotient)
            (F.restrict 60 (E.fundamental 3) ∙ cong (coHomFun∙ 60 w) (Read.Component.reads P6 39 X o (3 , tt)))
            ∙ cong ∣_∣₂ (∘∙-assoc (o (3 , tt)) w C.quotient)

private module SixteenLateSurjection where
  -- The third stage of stem sixteen has order at most two.
  -- Any homomorphism taking a nonzero value there is onto.
  open import Cubical.Algebra.Group.Base using (Group₀)
  open import Cubical.Algebra.Group.Morphisms using (GroupHom; isSurjective)
  open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
  open import Cubical.Relation.Nullary using (¬_)
  open import StemThree.BoundExhaustion using (exhausts)
  import CosetFamilies
  import SixteenSource
  open import SixteenIntegral using (separated)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Algebra.Group.Morphisms using (isInKer)
  open import BinaryTowerLES using (V)
  open import StemThree.FiniteFamilyBound using (Bound)
  open import StableTower using (T₁₂)
  import StableTimeline
  import SixteenEstimate

  module Over (t : T₁₂) where
    open StableTimeline.Over t using (X₃; module D₀; module D₁; module D₂)
    open SixteenEstimate.Over t using (f₃; third-bound)

    abstract
      small : Bound 2 (fst (V 61 X₃))
      small n x = T.map (λ { (c , e) → c , λ i j a →
        isInjective→isMono f₃ mono {x = x i} {y = x j} (e i j a) })
        (third-bound separated (SixteenSource.Over.missing t) n x)
        where
        mono : Cubical.Algebra.Group.Morphisms.isInjective f₃
        mono y h = D₂.vacant 61 tt _ (D₁.vacant 61 tt _ (D₀.vacant 61 tt _ h))

      onto : {H : Group₀} (p : GroupHom H (V 61 X₃)) (u : fst H) → ¬ isInKer p u → isSurjective p
      onto p u nz x = T.map (λ { (i , e) → fst pair i , e })
        (exhausts {m = 2} small (λ i → fst p (fst pair i)) (snd pair) x)
        where
        pair : CosetFamilies.Family 2 p
        pair = CosetFamilies.Pair.two p u nz

open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Order using (<→≢)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; isSurjective)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙)
open import BinaryTowerLES using (V; module SphereDouble)
open import StableTower
open import HopfWitnesses using (η₆₀; suspended)
open import MooreEtaCone using (two; module C; module Support)
import StemSeven.EtaPre as P
import TodaPreimage
import TodaPostcomposition
import Toda
import StableTimeline
import EtaStarChoice
import SixteenEstimate
import SixteenBinary

import FourteenMooreAxes

import LiftRepresentatives
open ST using (∣_∣₂)
open IsGroupHom

module Over (t : T₁₂) where
  import Cubical.Data.Empty
  open StableTimeline.Over t using
    (t₇; X₃; module B₃; module B₄; module B₅; X₆; o₆; module B₆; module C₆; o₇; module R₇′)
  open FourteenMooreAxes.Over t using (p; Late; both)
  open SixteenEstimate.Over t using (f₃; f₆; f₇)
  pre = P.With.At.by η₆₀ X₃
  open SixteenBinary.Over t using (High)
  private
    module L = C₆.Axis (5 , tt) using (kernel; r)

    abstract
      down : (v : S₊∙ 62 →∙ X₆) →
        fst f₃ ∣ p ∘∙ v ∣₂ ≡ fst f₆ ∣ v ∣₂
      down v = cong (fst f₃) (cong ∣_∣₂
        (∘∙-assoc B₃.S.projection (B₄.S.projection ∘∙ B₅.S.projection) v
          ∙ cong (B₃.S.projection ∘∙_) (∘∙-assoc B₄.S.projection B₅.S.projection v)))

    module Given (s : Late) where
      u = fst s
      module J = Toda.Triple u two η₆₀ using (Left; Right; coextension; extension; value)
      module F = TodaPreimage.At.Post u two η₆₀ p using (factor; post)
      module W = TodaPostcomposition.Along u (idfun∙ (S₊∙ 60)) u (∘∙-idˡ u) two η₆₀ using (same)

      abstract
        left : T.∥ J.Left ∥₁
        left = Iso.fun ST.PathIdTrunc₀Iso
          (cong ∣_∣₂ (SphereDouble.double 58 u) ∙ FourteenMooreAxes.Over.D.two t ∣ u ∣₂)

        vanishes : (l : J.Left) (r : J.Right) → fst L.r (J.value l r) ≡ 1π' 62
        vanishes l r = cong ∣_∣₂ (sym (∘∙-assoc (o₆ (5 , tt)) (J.extension l) (J.coextension r)))
          ∙ cong (fst (coHomHom∙ {G = ℤ/2} 62 (J.coextension r)))
            (Support.vanishes 60 (λ h → <→≢ (0 , refl) (sym h))
              (λ h → <→≢ (1 , refl) (sym h)) ∣ o₆ (5 , tt) ∘∙ J.extension l ∣₂)
          ∙ pres1 (snd (coHomHom∙ {G = ℤ/2} 62 (J.coextension r)))

        high : (l : J.Left) (r : J.Right) → High (fst f₃ (fst F.post (J.value l r)))
        high l r = T.rec T.squash₁ (λ { (v , z) → T.map
          (λ { ((w , a) , _) → ∣ w ∣₂ ,
            MooreEtaReading.On.Given.reads η₆₀ o₆ (J.extension l) suspended
              (o₇ (3 , tt)) (R₇′.incidence (snd t₇) (3 , tt)) r w
              (a ∙ cong (J.extension l ∘∙_) (W.same r))
              (subst (λ z′ → FourteenMooreAxes.Over.A.Reads t z′ ∣ o₆ (3 , tt) ∣₂)
                (sym (C.specified-extension-codomain u l)) (fst (snd s))) ,
            cong (fst f₆) (cong ∣_∣₂ a) ∙ sym (down (J.extension l ∘∙ J.coextension r)) })
          (LiftRepresentatives.Along.realize 61 B₆.S.projection
            (J.extension l ∘∙ J.coextension r) v z) }) (L.kernel tt (J.value l r) (vanishes l r))

        multiple : T.∥ Σ[ x ∈ π' 61 X₃ ] High (fst f₃ (fst pre x)) ∥₁
        multiple = T.rec2 T.squash₁ (λ l r → T.map (λ { (w , e) →
          ∣ w ∣₂ , subst (λ y → High (fst f₃ y)) (sym e) (high l r) })
          (F.factor (snd (snd s)) l r)) left EtaStarChoice.right

  abstract
    multiple : T.∥ Σ[ x ∈ π' 61 X₃ ] High (fst f₃ (fst pre x)) ∥₁
    multiple = T.rec T.squash₁ (λ s → Given.multiple (snd s)) both

    onto : isSurjective pre
    onto = T.rec (isPropΠ λ _ → T.squash₁) (λ { (x , m) → SixteenLateSurjection.Over.onto t pre x
      (λ h → T.rec Cubical.Data.Empty.isProp⊥ (λ { (v , nz , e) → SixteenBinary.Over.high t v nz
        (e ∙ cong (fst f₃) h ∙ pres1 (snd f₃)) }) m) }) multiple
