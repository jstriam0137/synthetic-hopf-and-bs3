{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenTen where

-- The two independent classes in the eighth stem are killed by
-- postcomposition with W₁₀. Hence E₁₀ is an isomorphism here.

open import Cubical.Foundations.Prelude
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T

private module SeventeenTenFactor where
  -- The two axes on S¹⁹ can be tested before stabilization.
  -- The first one vanishes. Postcomposing the second bracket with
  -- W₁₀ and sliding six into its middle gives ⟨σν,η²η,ν⟩.
  -- Both outer products vanish, leaving just the ν image.

  open import Cubical.HITs.SetTruncation using (∣_∣₂)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  import StemSeven.EtaPre as Pre

  private module TodaMiddleFactor where
    -- Split the middle letter bc of ⟨a,bc,d⟩ at a pair of null products.
    -- When a has zero image in the target degree, every value factors
    -- through Σd. This uses the whole coset, with no choice of nulls.
    open import Cubical.Foundations.Pointed
    open import Cubical.Data.Nat.Base using (ℕ; suc)
    import Cubical.HITs.SetTruncation as ST
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
    import HigherStems.TodaNullVariation as Variation
    import TodaCoset
    import TodaSlide
    import TodaNullFactor

    module At {m n : ℕ} {B C D : Pointed₀} (a : C →∙ D) (b : B →∙ C)
      (c : S₊∙ (suc n) →∙ B) (d : S₊∙ (suc m) →∙ S₊∙ (suc n)) where
      module S = TodaSlide.Left a b c d using (module Source; module Target; member)
      module W = TodaCoset.For a (b ∘∙ c) d using (G; L; R; difference; post; pre)
      private
        module N = TodaNullFactor.At {E = D} c d using (factor; r)
        module R = Variation.SameLeftClass (a ∘∙ b) (const∙ B D) c d using (member)
        module G = GroupStr (snd W.G)
        module L = GroupStr (snd W.L)
      open IsGroupHom

      abstract
        factors : ∣ a ∘∙ b ∣₂ ≡ ∣ const∙ B D ∣₂ → ∣ c ∘∙ d ∣₂ ≡ ∣ const∙ _ _ ∣₂ →
          ((x : fst W.R) → isInKer W.post x) →
          (x : fst W.G) → S.Target.Member x → isInIm W.pre x
        factors p q kill x h = T.rec T.squash₁ step (S.Source.from-null-classes
          (cong (ST.map (_∘∙ c)) p ∙ cong ∣_∣₂ N.r) q)
          where
          step : S.Source.Candidate → isInIm W.pre x
          step (v , t) = T.rec T.squash₁ (λ { (k , e) →
            let path = cong (λ z → ∣ k ∘∙ z ∣₂) (sym (Pre.With.to-normal d)) ∙ e
            in T.map (λ { (u , w , r) → u L.· ∣ k ∣₂ ,
              pres· (snd W.pre) u ∣ k ∣₂ ∙ cong (fst W.pre u G.·_)
                (path ∙ sym (G.·IdR v) ∙ cong (v G.·_) (sym (kill w))) ∙ r })
              (W.difference (v , S.member v t) (x , h)) })
            (N.factor v (R.member p v t))

  open import Cubical.Foundations.Pointed using (_∘∙_)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import LowProducts using (η; ν)
  open import SuspensionComposition using (iterate; raise; module Post)
  open import ReadSuspensions using (on-map)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import SeventeenTenProducts
  import EpsilonTriple as Triple
  import ConeMarked as M
  import EtaSigma
  import EighthStem as Eight
  import StableTodaLift
  import HigherStems.TodaNaturality as Natural
  import TodaLeftMultiple

  open IsGroupHom

  up = iterate 17 9 9
  P = π'∘∙Hom 26 w
  Q = compGroupHom up P
  by-ν = Pre.With.At.by (ν 18) (S₊∙ 10)
  A = π'Gr 26 (S₊∙ 10)

  private
    module G = GroupStr (snd A)
    module H = GroupTheory A using (invInv)
    module X = GroupStr (snd (π'Gr 26 (S₊∙ 19)))
    module Y = GroupStr (snd (π'Gr 23 (S₊∙ 10)))
    module Rise = StableTodaLift.Raise M.η₁₀ Triple.g Triple.h using (odd)
    g = raise 13 10 8 Triple.g
    module Apply = Natural.Post w (η 16) (raise 13 10 9 Triple.g) (ν 18) using (member)
    module Slide = TodaLeftMultiple.At (w ∘∙ η 16) s g (ν 18) 6 using (send)
    module Factor = TodaMiddleFactor.At s square last-η (ν 18) using (factors)

    abstract
      middle : pos 6 ℤ[ π'Gr 22 (S₊∙ 20) ]· ∣ raise 13 10 9 Triple.g ∣₂ ≡ ∣ cube ∣₂
      middle = cong (pos 6 ℤ[ π'Gr 22 (S₊∙ 20) ]·_)
        (sym (on-map 13 10 9 Triple.g) ∙ cong (fst (iterate 13 10 9)) Triple.twice
          ∙ homPresℤ· (iterate 13 10 9) ∣ M.ν₁₁ ∣₂ (pos 2))
        ∙ sym (multiply (π'Gr 22 (S₊∙ 20)) ∣ ν 15 ∣₂ 6 2) ∙ twelve

      negative : (x : Triple.B.Classes) → Triple.B.Member x →
        isInIm by-ν (fst P (X.inv (fst up x)))
      negative x t = Factor.factors first-null last-null killed _
        (Slide.send cube six middle _ (Apply.member _ (Rise.odd 4 x t)))

  abstract
    first : isInKer Q Eight.ση
    first = cong (fst Q) (sym EtaSigma.commute)
      ∙ cong (fst P) (Post.natural 17 10 9 M.η₁₀ 9 ∣ EtaSigma.σ₁₁ ∣₂)
      ∙ composite (fst (iterate 17 10 9) ∣ EtaSigma.σ₁₁ ∣₂)

    image : (x : Triple.B.Classes) → Triple.B.Member x → isInIm by-ν (fst Q x)
    image x t = T.map (λ { (v , e) → Y.inv v ,
      presinv (snd by-ν) v ∙ cong G.inv (e ∙ presinv (snd P) (fst up x))
        ∙ H.invInv (fst Q x) }) (negative x t)

private module TenNuDetection where
  -- The ν image from π₂₄(S¹⁰) is detected by one suspension.
  -- Its order-sixteen axis is σ², which ν annihilates. The other
  -- axis must survive since κ desuspends and κν is nonzero.
  open import Cubical.Foundations.Equiv using (secEq; invEq)
  open import Cubical.Foundations.Pointed using (_∘∙_; ∘∙-assoc)
  import Cubical.Data.Sum as Sum
  import Cubical.Data.Empty as Empty
  open import Cubical.Relation.Nullary using (¬_)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; compSurjective)
  open import StableStems.SeventhRange using () renaming (projection to σ)
  open import MarkedSeventh using (seventh-stem-at-one)
  open import LowProducts using (ν)
  open import SuspensionComposition using (iterate; raise; module Post)
  open import ReadSuspensions using (on-map)
  open import FourteenSevenEleven using (marked-ten)
  open import TenBinaryChart using (σ²₁₀; module Q)
  open import FourteenTwelfthSplit using (A₁₀)
  import BS3OctonionicProjection as Oct
  import MarkedNullHopf
  import FourteenthOctonion as O
  import FourteenthDescent as D
  import FourteenStable as Stable
  import KappaNuSphere as K
  import KappaNuStable
  import IndexedSuspensions as I
  import SuspensionThrough as Chain
  import HopfWitnesses as W
  import BinaryQuotientTest
  import StemSeven.EtaPre as Pre
  open IsGroupHom
  open ST using (∣_∣₂)

  by-ν = Pre.With.At.by (ν 18) (S₊∙ 10)
  E = iterate 26 9 1
  read = compGroupHom by-ν E

  private
    up = iterate 23 9 6
    stop = iterate 26 9 36
    abstract
      square : σ²₁₀ ≡ ∣ σ 1 ∘∙ σ 8 ∣₂
      square = cong (fst (iterate 21 7 2)) (cong (fst O.post) (seventh-stem-at-one 6))
        ∙ Post.natural 21 14 7 Oct.projection 2 ∣ σ 6 ∣₂

      null : ∣ σ 8 ∘∙ ν 19 ∣₂ ≡ 1π' 27
      null = sym (Post.natural 21 18 11 (σ 3) 5 ∣ ν 14 ∣₂)
        ∙ cong (fst (iterate 21 11 5)) MarkedNullHopf.full
        ∙ pres1 (snd (iterate 21 11 5))

      kills : isInKer by-ν σ²₁₀
      kills = cong (fst by-ν) square ∙ cong ∣_∣₂ (∘∙-assoc (σ 1) (σ 8) (ν 19))
        ∙ cong (fst (π'∘∙Hom 26 (σ 1))) null ∙ pres1 (snd (π'∘∙Hom 26 (σ 1)))

      lifts : isSurjective up
      lifts = compSurjective D.Ten.E (iterate 24 10 5) D.ten D.eleven

      lifted : ν 19 ≡ raise 6 3 20 W.ν
      lifted = I.Maps.unpack 26 23 (ν 19) (raise 6 3 20 W.ν) (Chain.from-below 3 19 W.ν)

      right : fst (iterate 26 23 36) ∣ ν 19 ∣₂ ≡ ∣ W.ν₆₀ ∣₂
      right = cong (fst (iterate 26 23 36)) (cong ∣_∣₂ lifted)
        ∙ on-map 26 23 36 (raise 6 3 20 W.ν) ∙ cong ∣_∣₂ (sym
        (I.Maps.unpack 62 59 W.ν₆₀ (raise 26 23 36 (raise 6 3 20 W.ν)) (I.combine 6 3 20 36 W.ν)))

      product : (x : fst A₁₀) → fst stop (fst by-ν x) ≡
        fst K.by-nu (fst (iterate 29 15 30) (fst up x))
      product = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
        Post.natural 26 23 9 g 36 ∣ ν 19 ∣₂
        ∙ cong (fst (π'∘∙Hom 62 (raise 23 9 36 g))) right
        ∙ cong (fst K.by-nu) (sym (on-map 23 9 36 g)
          ∙ I.Classes.unpack 59 45 (fst (iterate 23 9 36) ∣ g ∣₂)
            (fst (iterate 29 15 30) (fst up ∣ g ∣₂)) (Chain.split 23 9 6 30 ∣ g ∣₂))

      survives : (x : fst A₁₀) → fst up x ≡ Stable.κ → ¬ isInKer read x
      survives x e z = KappaNuStable.nonzero
        (sym (product x ∙ cong (fst K.by-nu)
          (cong (fst (iterate 29 15 30)) e
            ∙ sym (I.Classes.unpack 59 45 K.F.kappa-at
              (fst (iterate 29 15 30) Stable.κ) (I.through 14 0 30 Stable.κ))))
          ∙ I.Classes.unpack 62 45 (fst stop (fst by-ν x)) (fst (iterate 27 10 35) (fst read x))
            (Chain.split 26 9 1 35 (fst by-ν x))
          ∙ cong (fst (iterate 27 10 35)) z ∙ pres1 (snd (iterate 27 10 35)))

    module With (a : Q.Mark A₁₀ σ²₁₀) where
      module Test = BinaryQuotientTest.At 14 (fst a) using (module Compare)
      killed = cong (fst by-ν) (snd a) ∙ kills
      module B = Test.Compare read by-ν (cong (fst E) killed ∙ pres1 (snd E)) killed

      abstract
        reflects : (x : fst A₁₀) → isInKer read x → isInKer by-ν x
        reflects x z = T.rec (ST.squash₂ _ _) (λ { (v , t) →
          Sum.rec (λ p → p) (λ p → Empty.rec (survives v t (cong (fst E) (sym p) ∙ z)))
            (B.either v (survives v t) x) }) (lifts Stable.κ)

  abstract
    reflects : (x : fst A₁₀) → isInKer read x → isInKer by-ν x
    reflects x z = T.rec (ST.squash₂ _ _) (λ a → With.reflects a x z) marked-ten

open import Cubical.Foundations.Equiv using (secEq; invEq)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π')
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import StableStems.Range using (module Stem)
open import BinaryFlagChart using (Triple)
open import BinaryQuotientTest using (exchange)
open SeventeenTenFactor
open import SeventeenEleven using (twenty-eight-eleven)
import EighthClassification as Eight
import EighthStem as Cone
import EtaSigma
import EpsilonTriple as TripleBracket
import BinaryQuotientTest as Test

import JamesGap
import SeventeenTwelve

module Ten = JamesGap.At 8 24
open Ten public using () renaming (E to E₁₀)

private
  module Axis = Test.At 0 (compGroupEquiv exchange Eight.stable) using (module Compare)
  module Compare = Axis.Compare Cone.i₊ Q
    (cong (fst Cone.i₊) Eight.second ∙ EtaSigma.killed) (cong (fst Q) Eight.second ∙ first) using (zero)

  abstract
    right : (x : TripleBracket.B.Classes) → TripleBracket.B.Member x → isInKer Q x
    right x t = T.rec (ST.squash₂ _ _) (λ { (v , e) →
      sym e ∙ TenNuDetection.reflects v
        (cong (fst E₁₀) e ∙ Ten.Current.killed (fst up x)) }) (image x t)

    both : (x : TripleBracket.B.Classes) → isInKer Q x
    both x = T.rec (ST.squash₂ _ _) (λ { (v , t) →
      Compare.zero v (TripleBracket.detected v t) (right v t) x }) TripleBracket.exists

abstract
  zero : (x : π' 27 (S₊∙ 19)) → isInKer P x
  zero x = cong (fst P) (sym (secEq (fst (Stem.stabilize 8 9)) x))
    ∙ both (invEq (fst (Stem.stabilize 8 9)) x)

  injective : isInjective E₁₀
  injective = Ten.mono (1 , refl) (0 , refl) zero

step = BijectionIsoToGroupEquiv (bijIso E₁₀ injective SeventeenTwelve.ten)

twenty-seven-ten : GroupEquiv Triple A
twenty-seven-ten = compGroupEquiv twenty-eight-eleven (invGroupEquiv step)

abstract
  suspends : (x : fst Triple) →
    fst E₁₀ (fst (fst twenty-seven-ten) x) ≡ fst (fst twenty-eight-eleven) x
  suspends x = secEq (fst step) _
