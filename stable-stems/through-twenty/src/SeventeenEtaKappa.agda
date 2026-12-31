{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenEtaKappa where

-- The fourth suspension of the binary generator of π₁₈(S³).

module Descent where
  -- A map out of the suspended Moore space need only desuspend on
  -- the bottom cell. Its extension one sphere lower gives the same
  -- composite, and its James image factors through the top cell.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.HLevels using (isPropΠ)
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Sigma using (_×_; ΣPathP)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.HITs.Susp using (north; south; merid)
  import Cubical.HITs.SetTruncation as ST
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.Loopspace using (Ω)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; suspMap)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; isSurjective)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import CofiberBottomComparison using (S; E; up; compose; natural; module Along)
  open import LowMoore using (module Space)
  import StemSeven.EtaPre as Pre
  import LoopHopf
  open ST using (∣_∣₂)
  open IsGroupHom

  module M = Space 9 2
  module T₀ = M.Into (Ω (S₊∙ 5)) using (extend; image)
  module L = LoopHopf.Between (S₊∙ 4) (S₊∙ 8)

  A = π'Gr 10 (S₊∙ 5)
  B = π'Gr 11 (S₊∙ 6)
  C = π'Gr 19 (S₊∙ 5)
  D = π'Gr 20 (S₊∙ 6)
  s = suspMapπ'Hom {A = S₊∙ 5} 10
  t = suspMapπ'Hom {A = S₊∙ 5} 19

  Bottom = (x : fst A) → pos 2 ℤ[ A ]· x ≡ 1π' 11
  Six = (u : S₊∙ 13 →∙ S₊∙ 6) (x : fst (π'Gr 20 (S₊∙ 13))) → isInKer (π'∘∙Hom 20 u) x
  Nine = (u : S₊∙ 12 →∙ S₊∙ 9) (x : fst (π'Gr 19 (S₊∙ 12))) → isInKer (π'∘∙Hom 19 u) x

  private
    module FromBottom (v : M.M →∙ Ω (S₊∙ 5)) where
      u = up v
      b = fst (L.Source.up 9) ∣ v ∘∙ M.bottom ∣₂
      abstract
        value : ∣ E u ∘∙ E (E M.bottom) ∣₂ ≡ fst s b
        value = cong ∣_∣₂ (sym (compose (E M.bottom) u)
          ∙ cong E (sym (natural M.bottom v))
          ∙ Pre.With.to-normal (up (v ∘∙ M.bottom))
          ∙ cong (suspMap 10)
            (ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) , refl)))

        read : (β : S₊∙ 19 →∙ M.M) →
          ∣ E u ∘∙ E (E β) ∣₂ ≡ fst t (fst (L.Source.up 18) ∣ v ∘∙ β ∣₂)
        read β = cong ∣_∣₂ (sym (compose (E β) u)
          ∙ cong E (sym (natural β v))
          ∙ Pre.With.to-normal (up (v ∘∙ β))
          ∙ cong (suspMap 19)
            (ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) , refl)))

  module At (h : L.James) (off : (x : fst A) → isInKer (L.H h 9) x)
    (two : Bottom) (onto : isSurjective s) (six : Six) (nine : Nine) where
    module With (β : S₊∙ 19 →∙ M.M) where
      private
        module J = Along M.degree β using (module Once; module Twice; t)
        module R = J.Once (S₊∙ 9) (λ u → nine u ∣ E J.t ∣₂) using (vanishes)
        module U = J.Twice (S₊∙ 6) (λ u → six u ∣ E (E J.t) ∣₂) using (compare)

        abstract
          extension : (w : fst A) → T.∥ Σ[ v ∈ (M.M →∙ Ω (S₊∙ 5)) ] FromBottom.b v ≡ w ∥₁
          extension w = T.rec T.squash₁ (λ { (v , e) → rep v e })
            (T₀.extend (fst (L.Source.down 9) w) (sym (homPresℤ· (L.Source.down 9) w (pos 2))
              ∙ cong (fst (L.Source.down 9)) (two w) ∙ pres1 (snd (L.Source.down 9))))
            where
            rep : (z : ST.∥ M.M →∙ Ω (S₊∙ 5) ∥₂) → T₀.image z ≡ fst (L.Source.down 9) w →
              T.∥ Σ[ v ∈ (M.M →∙ Ω (S₊∙ 5)) ] FromBottom.b v ≡ w ∥₁
            rep = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁))
              λ v e → T.∣ v , cong (fst (L.Source.up 9)) e ∙ Iso.sec (fst (L.Source.adj 9)) w ∣₁

          bottom : (v : M.M →∙ Ω (S₊∙ 5)) → ∣ (h ∘∙ v) ∘∙ M.bottom ∣₂ ≡ 1π' 10
          bottom v = cong ∣_∣₂ (∘∙-assoc h v M.bottom)
            ∙ sym (cong (fst (π'∘∙Hom 9 h)) (Iso.ret (fst (L.Source.adj 9)) ∣ v ∘∙ M.bottom ∣₂))
            ∙ sym (Iso.ret (fst (L.Target.adj 9)) _)
            ∙ cong (fst (L.Target.down 9)) (off (FromBottom.b v)) ∙ pres1 (snd (L.Target.down 9))

          hopf : (v : M.M →∙ Ω (S₊∙ 5)) →
            isInKer (L.H h 18) (fst (L.Source.up 18) ∣ v ∘∙ β ∣₂)
          hopf v = cong (fst (L.Target.up 18))
            (cong (fst (π'∘∙Hom 18 h)) (Iso.ret (fst (L.Source.adj 18)) ∣ v ∘∙ β ∣₂)
              ∙ cong ∣_∣₂ (sym (∘∙-assoc h v β)) ∙ R.vanishes ∣ h ∘∙ v ∣₂ (bottom v))
            ∙ pres1 (snd (L.Target.up 18))

      abstract
        descend : (f : S (S M.M) →∙ S₊∙ 6) →
          T.∥ Σ[ z ∈ fst C ] (fst t z ≡ ∣ f ∘∙ E (E β) ∣₂) × isInKer (L.H h 18) z ∥₁
        descend f = T.rec T.squash₁ (λ { (w , p) → T.map
          (λ { (v , e) → fst (L.Source.up 18) ∣ v ∘∙ β ∣₂ ,
            sym (FromBottom.read v β) ∙ U.compare (E (FromBottom.u v)) f (FromBottom.value v ∙ cong (fst s) e ∙ p) ,
            hopf v }) (extension w) }) (onto ∣ f ∘∙ E (E M.bottom) ∣₂)

module Bottom where
  -- The only possible bottom class on S⁵ is ν₅², a suspension.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Fin.Base using (fone)
  import Cubical.Data.Empty as Empty
  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer; isSurjective)
  open import StemSeven.TwoRims using (five)
  open import StemSeven.Cyclic120 using (module Chart)
  open import CayleyDicksonPointedProjection using (projection-pointed)
  open import LowProducts using (η; ν; ν·ν)
  open import UnstableClient using (eleven-five; module AtEleven; first)
  open import SuspensionComposition using (iterate; module Post)
  open import HopfLiftDesuspension using (suspend-composite-at)
  open import FiveFibre using (James; Agreement)
  import MarkedSixth
  import FiveFibre
  module J = Descent
  open IsGroupHom
  open ST using (∣_∣₂)

  private
    v = ∣ ν 0 ∘∙ ν 3 ∣₂
    rise = iterate 10 4 3
    e = AtEleven.eleven five
    abstract
      active : ¬ (v ≡ 1π' 11)
      active p = MarkedSixth.nonzero (sym (ν·ν 0)
        ∙ sym (Post.natural 10 7 4 (ν 0) 3 ∣ ν 3 ∣₂)
        ∙ cong (fst rise) p ∙ pres1 (snd rise))

      mark : fst (fst eleven-five) fone ≡ v
      mark = choose (invEq (fst eleven-five) v) (secEq (fst eleven-five) v)
        where
        choose : (i : _) → fst (fst eleven-five) i ≡ v → fst (fst eleven-five) fone ≡ v
        choose (0 , _) p = Empty.rec (active (sym p ∙ pres1 (snd eleven-five)))
        choose (1 , _) p = p
        choose (2 , ())

  abstract
    onto : isSurjective J.s
    onto w = T.∣ invEq (fst e) w , secEq (fst e) w ∣₁

    two : J.Bottom
    two = Chart.period 1 J.A eleven-five

  module At (h : James) (p : Agreement h) where
    module A = J.L.With h (FiveFibre.On.j h p) (λ _ → refl) 9
    private f = J.L.H h 9

    abstract
      off : (z : fst J.A) → isInKer f z
      off z = cong (fst f) (sym (secEq (fst eleven-five) z)) ∙ cases (invEq (fst eleven-five) z)
        where
        cases : (i : _) → isInKer f (fst (fst eleven-five) i)
        cases (0 , _) = cong (fst f) (pres1 (snd eleven-five)) ∙ pres1 (snd f)
        cases (1 , _) = cong (fst f)
          (mark ∙ cong ∣_∣₂ (sym (suspend-composite-at 6 9 projection-pointed (ν 2))))
          ∙ A.annihilate ∣ projection-pointed ∘∙ ν 2 ∣₂
        cases (2 , ())

module Top where
  -- The possible top-cell correction in π₁₃(S⁶) dies on the eighth
  -- stem. Its suspension is even on S⁷, and E₆ loses no involutions.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as ST
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; suspMap)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInjective)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import StemSeven.Cyclic120 using (module Chart)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import ThreeByThree using (send; Period)
  open import StableStems.Range using (module Stem)
  open import PeriodCharts using (along; both; period)
  open import ChosenCharts using (C)
  open import EighthClassification using (eighth-stem)
  open import UnstableClient using (thirteen-six; fourteen-seven)
  open import HopfLiftDesuspension using (suspend-composite-at)
  open import FifteenSixLift using (E₆; d; K; A₇)
  open import FifteenSixExact using (A₆)
  open import FifteenMiddle using (twenty-two-seven)
  open Descent using (Six)
  import FifteenSixIntegral as SixIntegral
  import StemSeven.EtaPre as Pre
  open ST using (∣_∣₂)

  private
    B = π'Gr 12 (S₊∙ 6)
    U = π'Gr 13 (S₊∙ 7)
    s = suspMapπ'Hom {A = S₊∙ 6} 12
    module Upper = Chart 119 U fourteen-seven using (divide)

    abstract
      two : (x : fst (Stem.G 8 3)) → Period 2 (Stem.G 8 3) x
      two = along 2 (eighth-stem 3) (both {C 2} {C 2} 2 (period 1 1) (period 1 1))

      mono : isInjective d
      mono x p = T.rec (GroupStr.is-set (snd K) _ _)
        (λ a → SixIntegral.Given.X.monic a x p) twenty-two-seven

      kill : (x : fst A₆) → Period 2 A₆ x → fst E₆ x ≡ 1π' 22 → x ≡ 1π' 21
      kill x p t = cong fst (mono (x , multiply A₆ x 2 2 ∙ cong (pos 2 ℤ[ A₆ ]·_) p
        ∙ rUnitℤ· A₆ (pos 2)) t)

      raised : (f : S₊∙ 13 →∙ S₊∙ 6) (g : S₊∙ 21 →∙ S₊∙ 13) →
        fst E₆ ∣ f ∘∙ g ∣₂ ≡ 1π' 22
      raised f g = cong ∣_∣₂ (suspend-composite-at 12 20 f g)
        ∙ cong (fst pre) (sym (snd y)) ∙ homPresℤ· pre (fst y) (pos 2) ∙ vanishes (fst y)
        where
        y : Σ[ x ∈ fst U ] pos 2 ℤ[ U ]· x ≡ fst s ∣ f ∣₂
        y = Upper.divide 59 2 refl (fst s ∣ f ∣₂)
          (send {n = 60} s ∣ f ∣₂ (Chart.period 59 B thirteen-six ∣ f ∣₂))
        pre : GroupHom U A₇
        pre = Pre.With.At.by g (S₊∙ 7)
        vanishes : (x : fst U) → Period 2 A₇ (fst pre x)
        vanishes = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
          send {n = 2} (π'∘∙Hom 21 u) ∣ suspMap 20 g ∣₂
            (send {n = 2} (suspMapπ'Hom 20) ∣ g ∣₂ (two ∣ g ∣₂))

  abstract
    vanishes : Six
    vanishes f = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
      kill ∣ f ∘∙ g ∣₂ (send {n = 2} (π'∘∙Hom 20 f) ∣ g ∣₂ (two ∣ g ∣₂)) (raised f g)

-- The involution x on S³ stabilizes to ηκ. More precisely
-- E⁴x = η₇(Eκ₇). Since η₆ν₇ = 0, the Moore bracket for κ₇
-- factors after postcomposition through its suspended right
-- entry. The bottom and top cell calculations then place the
-- product in the kernel of H₅.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sum.Base as Sum using ()
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StableStems.Vanishing using (fourth-stem)
open import StemSeven.Cyclic120 using (module Chart)
open import LowProducts using (η; ν)
open import UnstableClient using (first)
open import SuspensionComposition using (iterate; module Post)
open import ThreeByThree using (send; Period)
open import StemSeven.TorsionTransfer using (inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import FiveDouble using (division)
import FifteenFifthExponent
open import FiveFibre using (James; Agreement)
open import FifteenFifthInclusion using (x; a; A₅; H; module On)
open import FifteenSixExact using (E₅; A₆)
open import FifteenSixLift using (E₆)
open import KappaSeven using (κ₇)
import KappaMoore
open KappaMoore.Cell using (M; α)
open import CofiberBottomComparison using (S; E)
import HigherStems.TodaNaturality as Natural
import HigherStems.TodaNullVariation as Variation
import TodaNullFactor
import StemSeven.EtaPre as Pre

import FiveJames
import KappaSeven
import KappaStabilization
import FifteenEta
import FourteenBinary
import FifteenMark
import NuEightAction
module J = Descent
open IsGroupHom
open ST using (∣_∣₂)

product = π'∘∙Hom 20 (η 3)
y = fst product κ₇

private
  u = π'∘∙Hom 21 (η 4)
  s = suspMapπ'Hom {A = S₊∙ 7} 20

  abstract
    live : ¬ (fst E₆ y ≡ 1π' 22)
    live p = FifteenMark.nonzero
      (sym (Post.natural 20 6 5 (η 3) 11 κ₇
        ∙ cong (fst FifteenEta.product) KappaStabilization.stabilizes ∙ FourteenBinary.eta)
        ∙ cong (fst (iterate 21 6 10)) p ∙ pres1 (snd (iterate 21 6 10)))

    twice : Period 2 (π'Gr 21 (S₊∙ 7)) (fst u (fst s κ₇))
    twice = ST.elim {B = λ z → Period 2 (π'Gr 21 (S₊∙ 7)) (fst u (fst s z))}
      (λ _ → isProp→isSet (ST.squash₂ _ _))
      (λ g → send {n = 2} (Pre.With.At.by g (S₊∙ 7)) ∣ η 4 ∣₂
        (Chart.period 1 _ (first 4) ∣ η 4 ∣₂)) κ₇
    odd : pos 15 ℤ[ π'Gr 21 (S₊∙ 7) ]· fst E₆ y ≡ fst E₆ y
    odd = let z = fst E₆ y in
      sym (GroupStr.·IdR (snd (π'Gr 21 (S₊∙ 7))) _)
      ∙ snd (inverse 2 15 1 7 refl) (π'Gr 21 (S₊∙ 7)) z
        (cong (pos 2 ℤ[ π'Gr 21 (S₊∙ 7) ]·_) (Post.natural 20 6 5 (η 3) 1 κ₇) ∙ twice)
  module At (h : James) (p : Agreement h) where
    module R = J.At h (Bottom.At.off h p) Bottom.two Bottom.onto
      Top.vanishes NuEightAction.Nine.vanishes using (module With)

    module OnMap (β : S₊∙ 19 →∙ M) where
      module P = Natural.Post (η 3) (ν 2) (E α) (E β) using (module Source; member)
      module V = Variation.SameLeftClass (η 3 ∘∙ ν 2) (const∙ _ _) (E α) (E β) using (member)
      module F = TodaNullFactor.At {E = S₊∙ 6} (E α) (E β) using (factor)

      abstract
        factors : P.Source.Member κ₇ →
          T.∥ Σ[ g ∈ (S (S M) →∙ S₊∙ 6) ] ∣ g ∘∙ E (E β) ∣₂ ≡ y ∥₁
        factors m = F.factor y (V.member (isContr→isProp (fourth-stem 0) _ _)
          y (P.member κ₇ m))

    abstract
      same : fst E₆ (fst E₅ a) ≡ fst E₆ y
      same = T.rec (ST.squash₂ _ _) (λ { (β , _ , m) → T.rec (ST.squash₂ _ _)
        (λ { (g , e) → T.rec (ST.squash₂ _ _) (λ { (z , r , k) → compare z (r ∙ e) k })
          (R.With.descend β g) }) (OnMap.factors β m) }) KappaSeven.bracket
        where
        compare : (z : fst A₅) → fst E₅ z ≡ y → isInKer (H h) z → fst E₆ (fst E₅ a) ≡ fst E₆ y
        compare z r k = T.rec (ST.squash₂ _ _) (Sum.rec
          (λ q → Empty.rec (live (sym eq ∙ cong (fst E₆) (cong (fst E₅) q
            ∙ pres1 (snd E₅)) ∙ pres1 (snd E₆))))
          (λ q → cong (fst E₆) (cong (fst E₅) (sym q)) ∙ eq))
          (On.cases h p 1 z₂ (sym (multiply A₅ z 2 15) ∙ FifteenFifthExponent.At.exponent division z)
            (homPresℤ· (H h) z (pos 15) ∙ cong (pos 15 ℤ[ π'Gr 19 (S₊∙ 9) ]·_) k
              ∙ rUnitℤ· (π'Gr 19 (S₊∙ 9)) (pos 15)))
          where
          z₂ : fst A₅
          z₂ = pos 15 ℤ[ A₅ ]· z
          eq : fst E₆ (fst E₅ z₂) ≡ fst E₆ y
          eq = cong (fst E₆) (homPresℤ· E₅ z (pos 15) ∙ cong (pos 15 ℤ[ A₆ ]·_) r)
            ∙ homPresℤ· E₆ y (pos 15) ∙ odd

abstract
  four : fst (iterate 17 2 4) x ≡ fst u (fst s κ₇)
  four = T.rec (ST.squash₂ _ _) (λ { (h , p) → At.same h p }) FiveJames.extension
    ∙ Post.natural 20 6 5 (η 3) 1 κ₇
