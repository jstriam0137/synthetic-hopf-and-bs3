{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenFifthDouble where

-- The marked 3-line on S⁵ dies after two suspensions. Its nonzero
-- value is forced by the Moore reading, and reduction on S⁷ turns
-- divisibility by three into vanishing on this line.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as S using (∣_∣₂)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import ThreeByThree using (send; Period)

private module FifthRimBracketLift where
  -- Double a lifting of 32σ along the connecting map. Its realization
  -- then dies after E², but the left entry 64σ remains indivisible at 3.
  -- The two readings of the corrected bracket need the same choice of lift.

  open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
  open import Cubical.Data.Nat.Base using (ℕ; suc)
  open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; π'-comm; 1π')
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer; isSurjective)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupIso→GroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)

  private module FifthRimInput where
    -- For a ternary middle letter the entire obstruction to a lift of
    -- the bracket lies in the realization kernel in degree 21. Replace
    -- it by the product supplied by the cubic comparison.
    open IsGroupHom
    open import Cubical.Foundations.HLevels using (isPropΠ)
    open import Cubical.Foundations.Function using (_∘_; idfun)
    open import Cubical.Data.Sigma using (_×_)
    open import Cubical.HITs.Susp using (north; suspFun)
    open import Cubical.Algebra.Group.Properties using (module GroupTheory)
    open import StemSeven.TorsionTransfer using (module Torsion; inverse)
    open import StemSeven.JamesReading using (module M)
    open import PrimaryHeight using (cancel)
    open import RelativeMultiple using (Killed)
    open import HigherStems.ScalarComposition using (degree)
    open import IteratedReadout using (module J; up)
    open import FifthRimMoore using (module Via; b; compose; Y; Z; F; Axis; letter)
    open import FifthRimTransfer using (Middle; First; Bottom; Witness; module D; module At)
    open import RimRetraction using (fold)
    open import RimReadout using (j)
    import FifthRimRealization as Real
    import FifthMooreDescent as Read
    import FifthCubicCorrection as Correct
    import EtaAdjointBoundary
    import StemSeven.EtaPre as Pre

    module X = Real.Degree 16 using (E²; G; null; r)
    module L = Real.Degree 9
    module K = J M.stage using (adj; down)

    module A = M.InDegree 20
    module V = M.InDegree 10 using (realize)
    module G = M.InDegree 17 using (realize)
    R = π'Gr 19 Y
    U = π'Gr 17 M.stage
    down = GroupIso→GroupHom (K.adj 16)
    δ = compGroupHom down (π'∘∙Hom 16 b)
    Fix = (x : fst Correct.D.J₂) → Period 3 Correct.D.J₂ x → isInKer A.realize x → T.∥ Correct.Correction x ∥₁

    module Given (fix : Fix) (four : Killed 4 Correct.Z) where
      module From (base : fold north ≡ north) (c : Via.Criterion base)
          (three : Killed 3 Read.G)
          (descends : (x : fst Read.W) → Period 8 Read.H (fst Read.r x) →
            isInKer (Via.At.w base 19) x)
          (a : Middle) (low : Period 3 (π'Gr 19 (S₊∙ 17)) ∣ a ∣₂)
          (f : First) (left : T.∥ At.L.LeftNull a f ∥₁) (live : At.Detects a f) where
        module B = Via base using (module At; detect; test)
        module C = At.Given a f base three descends low left live using (module On)
        module E = Read.At base c using (bottom)
        private
          scale = Torsion.scale R (π'-comm 18 {A = Y}) 3
          module On (x : Bottom) (hit : ∣ B.detect ∘∙ x ∣₂ ≡ ∣ letter ∘∙ f ∣₂)
              (null : ∣ Real.read ∘∙ x ∣₂ ≡ 1π' 17) where
            w = ∣ x ∘∙ a ∣₂
            k = fst (up M.stage 19) (D.inv w)
            abstract
              per : Period 3 Correct.D.J₂ k
              per = send {n = 3} (up M.stage 19) (D.inv w) (presinv (snd scale) w
                ∙ cong D.inv (send {n = 3} (π'∘∙Hom 19 x) _ low) ∙ GroupTheory.inv1g R)
              dead : isInKer A.realize k
              dead = cancel {Correct.Z} 3 4 (inverse 3 4 1 1 refl) _
                (send {n = 3} A.realize k per) (four _)

              use : (z : Correct.D.Z₀) → Period 3 Correct.D.K ∣ z ∣₂ →
                (t : fst Correct.K) → isInKer V.realize t →
                fst (Pre.With.At.by z M.stage) t ≡ k → T.∥ Witness ∥₁
              use z p = S.elim (λ _ → isProp→isSet (isPropΠ λ _ → isPropΠ λ _ → T.squash₁)) λ g q e →
                C.On.obtain x (K.down 9 g) z hit
                (E.bottom (Iso.fun (fst (K.adj 9)) ∣ g ∣₂)) null
                (L.null ∣ K.down 9 g ∣₂ (cong (fst L.E²) (cong (fst V.realize) (Iso.ret (fst (K.adj 9)) ∣ g ∣₂) ∙ q)
                   ∙ pres1 (snd L.E²))) p
                (cong (w D.·_) (sym (EtaAdjointBoundary.With.down z M.stage ∣ g ∣₂)
                   ∙ cong (Iso.fun (fst (K.adj 19))) e ∙ Iso.sec (fst (K.adj 19)) (D.inv w))
                   ∙ D.·InvR w)

            abstract
              obtain : T.∥ Witness ∥₁
              obtain = T.rec T.squash₁ (λ { (z , t , p , q , e) → use z p t q e }) (fix k per dead)

        abstract
          obtain : (v : Axis) → fold ∘ suspFun (fst (j ∘∙ v)) ≡ idfun _ →
            (u : fst U) → fst δ u ≡ ∣ v ∘∙ f ∣₂ →
            isInKer X.E² (fst G.realize u) → T.∥ Witness ∥₁
          obtain v mark u eq k = see (fst down u)
            (compose 16 B.test b (fst down u) ∙ cong (fst (B.At.q 15)) eq ∙ B.At.axis 15 v mark ∣ f ∣₂)
            (X.null (fst down u) (cong (fst X.E²) (cong (fst G.realize) (Iso.ret (fst (K.adj 16)) u)) ∙ k))
            where
            see : (x : fst X.G) → fst (B.At.w 15) x ≡ ∣ letter ∘∙ f ∣₂ → isInKer X.r x →
              T.∥ Witness ∥₁
            see = S.elim (λ _ → isProp→isSet (isPropΠ λ _ → isPropΠ λ _ → T.squash₁)) On.obtain

  private module FifthRimPrimitive where
    -- The triple suspension of a primitive value on S¹⁰ is still
    -- primitive. Equivalently its image under the Moore letter survives.
    open IsGroupHom
    open import Cubical.Foundations.Equiv using (invEq)
    open import Cubical.Data.Nat using (snotz)
    open import Cubical.Data.Sigma using (_×_)
    open import Cubical.Data.Empty using (isProp⊥)
    open import Cubical.Relation.Nullary using (¬_)
    open import Cubical.HITs.Susp using (toSuspPointed)
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
    open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
    open import StemSeven.Cyclic120 using (module Chart)
    open import StemThree.TwoPrimaryReadout using (multiply)
    open import HigherStems.ScalarComposition using (target-degree)
    open import MooreThirteen using (G; M; inc; d; exact)
    open import IteratedReadout using (up³; module Unit)
    open import FifthRimMoore using (module I; letter; compose)
    open import FifthRimTransfer using (post)
    open import RelativeMultiple using (Killed)
    open import ChosenCharts using (C)
    import FifthMooreDescent as Read
    import ThirdPrimitive

    i = π'∘∙Hom 23 inc
    j = π'∘∙Hom 23 d
    f = compGroupHom Read.D.E i
    Primitive : fst Read.D.K → Type₀
    Primitive x = (z : fst Read.D.K) → ¬ (pos 3 ℤ[ Read.D.K ]· z ≡ x)

    abstract
      formula : (x : fst Read.D.K) → fst (up³ M 20) (fst post x) ≡ fst f x
      formula x = cong (fst (up³ M 20)) (compose 20 (Ω→ I.read) (toSuspPointed (S₊∙ 10)) x)
        ∙ I.loops 20 (fst (Unit.u (S₊∙ 10) 20) x)
        ∙ cong (fst (I.In.result 21)) (Unit.formula (S₊∙ 10) 20 x)

    module At (onto : isSurjective Read.D.E)
        (low : GroupEquiv (C 504) Read.D.K) (high : GroupEquiv (C 504) G)
        (three : Killed 3 Read.G) where
      private
        module A = Chart 503 Read.D.K low
        module B = Chart 503 G high using (detect; generator; period)
        module L = ThirdPrimitive.Action (π'-comm 19 {A = S₊∙ 10})
          post A.generator (three (fst post A.generator))

        abstract
          raised : (x : fst Read.D.K) → fst j (fst Read.D.E x) ≡ pos 3 ℤ[ G ]· fst Read.D.E x
          raised = S.elim (λ _ → S.isSetPathImplicit) λ g →
            target-degree {m = 22} {n = 11} (suspMap 21 (suspMap 20 g)) 3

          scalar : (v : fst G) → fst j v ≡ pos 3 ℤ[ G ]· v
          scalar v = T.rec (S.squash₂ _ _) (λ { (x , q) → cong (fst j) (sym q)
            ∙ raised x ∙ cong (pos 3 ℤ[ G ]·_) q }) (onto v)

          excludes : ¬ isInKer i B.generator
          excludes z = T.rec isProp⊥ (λ { (x , t) → snotz (B.detect 168
            (cong (pos 168 ℤ[ G ]·_) (sym t ∙ scalar x)
              ∙ sym (multiply G x 168 3) ∙ B.period x)) }) (exact B.generator z)

          initial : ¬ isInKer post A.generator
          initial z = T.rec isProp⊥ (λ { (x , t) → excludes (cong (fst i) (sym t)
            ∙ sym (formula x) ∙ cong (fst (up³ M 20)) (kill x) ∙ pres1 (snd (up³ M 20))) })
            (onto B.generator)
            where
            kill : (x : fst Read.D.K) → isInKer post x
            kill x = let k = pos (fst (invEq (fst low) x)) in
              cong (fst post) (sym (A.generates x)) ∙ homPresℤ· post A.generator k
                ∙ cong (k ℤ[ Read.G ]·_) z ∙ rUnitℤ· Read.G k

      abstract
        survives : (x : fst Read.D.K) → Primitive x → ¬ isInKer post x
        survives x t z = initial (L.detect x (λ u p → t u (sym p)) z
          (pos (fst (invEq (fst low) x))) (sym (A.generates x)))

  open IsGroupHom
  open import Cubical.Foundations.Equiv using (secEq; invEq)
  open import Cubical.Foundations.Function using (_∘_; idfun)
  open import Cubical.HITs.Susp using (north; suspFun)
  open import Cubical.Data.Nat using (snotz)
  open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
  open import Cubical.Algebra.Group.MorphismProperties using (compSurjective)
  open import ChosenCharts using (C; _⊕_)
  open import StemSeven.TorsionTransfer using (inverse)
  open import StemSeven.Cyclic120 using (module Chart)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import StableStems.Range using (module Stem)
  open import PeriodCharts using (along; both; period)
  open import PrimaryHeight using (powers; cancel)
  open import RelativeMultiple using (Killed)
  open import UnstableClient using (twelve-five)
  open import FifthRimGenerator using (σ; K; module Seven; module At)
  open import FifthRimTransfer using (Witness; First)
  open import FifthRimMoore using (Axis; module Via)
  open FifthRimInput using (δ; U; module G; module X; module Given)
  open import RimResidueBasis using (Primitive)
  open import RimRetraction using (fold)
  open import RimReadout using (j)
  open import RimShift using (F)
  open import BetaOne as B using (α₁)
  open import SuspensionComposition using (iterate)
  open import CubicJamesDescent using (module Degree)

  import FifthMooreDescent as Read
  import FifthCubicCorrection as Fix
  import MooreUnit
  import MooreProjection
  import TenthComplete
  import TenthSuspensions
  import ElevenPrimitiveDescent
  import TenthAlphaDescent
  import FourteenFifthComplete
  import FourteenFifthBounds

  open import Cubical.Foundations.HLevels using (isPropΠ)
  import Cubical.Data.Sigma
  module D = Degree 17 using (E; K)
  module R = Degree 18 using (E; K)
  private
    entry = pos 64 ℤ[ K ]· σ
    a = α₁ 12
    three = MooreUnit.With.period MooreProjection.fourteen

    abstract
      indivisible : Primitive entry
      indivisible z q = snotz (Seven.detect 80
        (cancel {K} 3 64 (inverse 3 64 1 21 refl) _ (sym (multiply K σ 3 80) ∙ Seven.period σ)
          (powers K σ 64 80 ∙ cong (pos 80 ℤ[ K ]·_) q ∙ sym (multiply K z 80 3) ∙ Seven.period z)))

      order : Killed 12 D.K
      order x = T.rec (S.squash₂ _ _) (λ chart → along 12 chart
        (both {C 4} {C 2 ⊕ C 3} 12 (period 3 3)
          (both {C 2} {C 3} 12 (period 1 6) (period 2 4))) x) TenthComplete.Lower.twenty-ten

      onto : isSurjective D.E
      onto = compSurjective TenthSuspensions.from-ten (iterate 21 11 1)
        TenthSuspensions.stable-ten (λ x → let e = fst (Stem.step 10 0) in T.∣ invEq e x , secEq e x ∣₁)

      dead : (x : fst U) → isInKer X.E² (fst G.realize (pos 2 ℤ[ U ]· x))
      dead x = FourteenFifthComplete.double-five _
        (cong (pos 3 ℤ[ RimShift.G ]·_) (homPresℤ· G.realize x (pos 2))
          ∙ sym (multiply RimShift.G (fst G.realize x) 3 2) ∙ FourteenFifthBounds.five _)

      lifting : (v : Axis) → T.∥ Σ[ x ∈ fst U ] (fst δ x ≡ fst (π'∘∙Hom 16 v) entry)
        Cubical.Data.Sigma.× isInKer X.E² (fst G.realize x) ∥₁
      lifting v = T.map (λ { (x , q) → (pos 2 ℤ[ U ]· x) ,
        homPresℤ· δ x (pos 2) ∙ cong (pos 2 ℤ[ F ]·_) q
        ∙ sym (multiply F _ 2 32) ∙ sym (homPresℤ· (π'∘∙Hom 16 v) σ (pos 64)) , dead x })
        (At.lift-axis v σ)

  module Using (test : Fix.Detects) (four : Killed 4 Fix.Z)
     (triple : isSurjective R.E)
     (low : GroupEquiv (C 504) R.K) (high : GroupEquiv (C 504) (π'Gr 23 (S₊∙ 13)))
     (base : fold north ≡ north) (c : Via.Criterion base) where
    private
      module A = Given (Fix.correct test (Chart.period 29 _ twelve-five) order onto) four
        using (module From)
      module D₀ = Read.At.Given base c triple (Chart.period 503 _ low) three using (reflects)
      module P = FifthRimPrimitive.At triple low high (Read.period three) using (survives)
      module For (f : First) (k : entry ≡ ∣ f ∣₂) where
        live = subst Primitive k indivisible
        module L = A.From base c (Read.period three) (D₀.reflects 8 (inverse 3 8 2 5 refl))
          a (B.three 12) f (Iso.fun S.PathIdTrunc₀Iso (TenthAlphaDescent.vanishes f))
          (λ x m → P.survives x (ElevenPrimitiveDescent.indivisible f live x m))

        abstract
          get : (v : Axis) → fold ∘ suspFun (fst (j ∘∙ v)) ≡ idfun _ → T.∥ Witness ∥₁
          get v mark = T.rec T.squash₁ (λ { (x , q , r) → L.obtain v mark x
            (q ∙ cong (fst (π'∘∙Hom 16 v)) k) r }) (lifting v)

    abstract
      obtain : (v : Axis) → fold ∘ suspFun (fst (j ∘∙ v)) ≡ idfun _ → T.∥ Witness ∥₁
      obtain v mark = use entry refl
        where
        use : (w : fst K) → entry ≡ w → T.∥ Witness ∥₁
        use = S.elim (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁)) λ f k → For.get f k v mark

open import Cubical.Data.Nat using (snotz)
open import Cubical.HITs.Susp using (north)
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
open import Cubical.Algebra.Group.Morphisms using (isInKer; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (idGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import ChosenCharts using (C)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import FifthRimTransfer using (Witness; Seventh; E²)
open import FifthRimMoore using (module Via; Axis)
open import FifthMooreDescent using (H)
open import EighteenFifthWitness as W using (module Axes; module Low; origin)
open import EighteenRimEntrance using (triple)
open import RimRetraction using (fold)
open import SeventhRimChart using (module Primary)
module LiftMap = FifthRimBracketLift using (module Using)
import RimPrimitive as P
import RimDesuspension
import EighteenFiveSixIntegral
import EighteenFifthAtThree as Five
import EighteenSeventhAtThree as Seven
import TernaryLine
import PrimaryHeight

private
  module A = GroupStr (snd P.V)
  module B = TernaryLine.At.Read H (π'-comm 21 {A = S₊∙ 5}) E² Five.chart using (kills)
  order = EighteenFiveSixIntegral.Given.five Five.reduced

  abstract
    criterion : (base : fold north ≡ north) (v : Axis) →
      fst P.p ∣ v ∣₂ ≡ fst P.E origin → Via.Criterion base
    criterion base v p = ∣ v ∣₂ , λ g h u r →
      P.At.For.detects u origin (λ k → snotz (Low.detect 1 (A.·IdR _ ∙ k))) (r ∙ p)
        g (λ _ → Chart.period 2 (C 3) idGroupEquiv _) h

    witness : T.∥ Witness ∥₁
    witness = T.rec2 T.squash₁ (λ { base (v , y , p , t , m) → T.rec T.squash₁ (λ { (w , q) →
      LiftMap.Using.obtain Five.reflect Five.five triple Axes.twenty-one-ten (Axes.eleven 0)
        base (criterion base v p) w (RimRetraction.marked (RimDesuspension.Pair.j ∘∙ w) q) })
        RimDesuspension.marked }) RimRetraction.choose W.represents

    eight : (x : fst H) → Period 3 H (pos 8 ℤ[ H ]· x)
    eight x = sym (multiply H x 3 8) ∙ order x

    reduce : (x : fst H) (v : fst Seventh) → pos 3 ℤ[ Seventh ]· v ≡ fst E² x →
      isInKer E² (pos 8 ℤ[ H ]· x)
    reduce x v p = sym q ∙ Seven.reduced _ (cong (pos 3 ℤ[ Seventh ]·_) q
      ∙ send {n = 3} E² _ (eight x))
      where
      q : pos 3 ℤ[ Seventh ]· (pos 8 ℤ[ Seventh ]· v) ≡ fst E² (pos 8 ℤ[ H ]· x)
      q = PrimaryHeight.powers Seventh v 3 8 ∙ cong (pos 8 ℤ[ Seventh ]·_) p
        ∙ sym (homPresℤ· E² x (pos 8))

abstract
  kills : (x : fst H) → Period 3 H x → isInKer E² x
  kills x h = T.rec (S.squash₂ _ _) (λ { (y , nz , m) → T.rec (S.squash₂ _ _)
    (λ { (v , p) → B.kills _ (eight y) nz (reduce y v p) x h }) m }) witness

  image : (x : fst H) → Period 8 Seventh (fst E² x)
  image x = sym (homPresℤ· E² x (pos 8)) ∙ kills _ (eight x)

  chart : T.∥ GroupEquiv (C 3) Primary.group ∥₁
  chart = Seven.one (kills W.value W.period)
