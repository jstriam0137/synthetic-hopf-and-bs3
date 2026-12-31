{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenLowMarked where

-- Integral coordinates on S², S³ and S⁴ in the seventeenth diagonal.

private module SeventeenSecondMarked where
  -- The complementary involution in π₂₀(S³).

  module RightTrack where
    -- The marked ninth-stem Moore system supplies an origin for
    -- the tracks of 2(8σ) after suspension. Freudenthal separates
    -- their desuspensions, so we obtain a definite component on S¹¹.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEquiv; invEq; retEq)
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Fin using (Fin; factorEquiv)
    open import Cubical.HITs.Sn.Base using (S₊∙)
    import Cubical.HITs.SetTruncation as ST
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective)
    open import StableStems.Range using (module Stem)
    open import HigherStems.ScalarComposition using (degree)
    open import EighthClassification using (eighth-stem)
    import StemSeven.EtaPre as Pre
    import MooreVariation
    import MooreNormalized
    import OneChoice
    import RimProjection
    import NinthStemCandidate as N
    import FifthBracketInput
    import SuspendedNullSelection as Choice
    import SuspendedTrackKernel

    d = degree 10 2
    module Tracks = Choice.Along d N.right-base using (module Select; Component; G; raise)

    private
      module A = Stem 8 using (step)
      systems : MooreVariation.Systems
      systems = invEq MooreVariation.classification
        (fst (OneChoice.recover RimProjection.complete))

      abstract
        origin : Tracks.Component 1
        origin = ST.map (λ q → cong₂ _∘∙_ (SuspendedTrackKernel.Pinch.At.ordinary 10 2)
          (Pre.With.to-normal N.right-base) ∙ q) systems

        mono : isInjective (Tracks.raise 1)
        mono x p = sym (retEq (fst (A.step 1)) x)
          ∙ cong (invEq (fst (A.step 1))) (p ∙ sym (IsGroupHom.pres1 (snd (A.step 1))))
          ∙ retEq (fst (A.step 1)) _

        source : Fin 4 ≃ fst (Tracks.G 0)
        source = compEquiv (invEquiv (factorEquiv {2} {2})) (fst (eighth-stem 1))

        target : Fin 4 ≃ fst (Tracks.G 1)
        target = compEquiv source (fst (A.step 1))

      module Pick = Tracks.Select 1 mono source target
        (Iso.fun ST.PathIdTrunc₀Iso FifthBracketInput.right) origin using (selected)

    right : ST.∥ d ∘∙ N.right-base ≡ const∙ _ _ ∥₂
    right = Pick.selected

  -- Lift the marked bracket on S⁵ to S³ using the ninth-stem
  -- choice of μ₃ and of the Moore system. The other filling is
  -- immaterial, because its variation is both 8-divisible and
  -- killed by 2 in a group of exponent twelve.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
  open import Cubical.Foundations.HLevels using (isSetΣSndProp; isSetΠ; isPropΠ; isProp×)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Fin.Base using (fzero; fone)
  open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.HITs.Susp using (suspFun∙)
  import Cubical.HITs.SetTruncation as S
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.Loopspace using (Ω)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import HigherStems.ScalarComposition using (source-degree; target-degree; pinchMultiple-class)
  open import HigherStems.HopfPrimary using (σ₂)
  open import StemSeven.TorsionTransfer using (inverse)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import ThreeByThree using (send; Period)
  open import SeventeenSuspension using (G)
  open import SeventeenThirdIntegral using (exponent)
  open RightTrack using (d; right)
  open import UnstableClient using (twelve-five)
  open import LowClassification using (eleven-two)
  open import ThirdJamesMark using (module L)
  open import JamesTest using (James; Agreement)
  open import JamesMuInput using (choice)
  open import JamesMuPoint using (m)
  open import NineDetector using (module Complements)
  open import SixteenJamesAxes using (module Complement)
  open import MuClassification using (james-value; exists; with-representative; module Candidate; module Charts)
  open import FifteenFifthBracket using (lifted; Witness)
  import StemSeven.EtaPre as Pre
  import NineGeometricKernel as Kernel
  import NineGeometric as Geo
  import FifteenFifthMarked as Mark
  import FifteenFifthBinary as Axis
  import CyclicInvolutionMatch
  import HigherStems.Toda as Toda
  import HigherStems.TodaNaturality as Natural
  import HigherStems.TodaNullVariation as Change
  import NinthStemCandidate as N
  import FifthBracketInput
  import FifthInvolution as V
  import MooreBracketPeriod
  open S using (∣_∣₂)
  open IsGroupHom

  private
    A = L.Source.up 18
    D = π'Gr 18 (S₊∙ 12)
    E = suspMapπ'Hom {A = S₊∙ 11} 17
    U = π'Gr 10 (Ω (S₊∙ 3))

    abstract
      involution : Geo.target ≡ V.u
      involution = CyclicInvolutionMatch.At.unique 29 twelve-five 15 refl _ V.u
        Geo.twice V.order Geo.nonzero V.nonzero

      reads : (h : James) (a : Agreement h) → fst (L.H h 10) m ≡ V.u
      reads h a = T.rec (S.squash₂ _ _) (λ c →
        let (t , p) = with-representative c in
          sym (R.uniform (fst (Complements.enumerate t) fzero)) ∙ cong (fst (L.H h 10)) p
            ∙ james-value h a c ∙ involution) exists
        where
        module R = Complement (L.H h 10)
          (Kernel.On.killed h a (fst (fst eleven-two) fone)) choice

      two : Period 2 U (fst (L.Source.down 10) m)
      two = send {n = 2} (L.Source.down 10) m
        (send {n = 2} (GroupEquiv→GroupHom
          (Charts.twelve-three choice)) (fzero , fone) refl)

      eight : pos 8 ℤ[ D ]· fst E ∣ σ₂ 2 ∣₂ ≡ ∣ N.right ∣₂
      eight = sym (homPresℤ· E ∣ σ₂ 2 ∣₂ (pos 8))
        ∙ cong (fst E) (pinchMultiple-class 17 8 (σ₂ 2))

      left : (f : S₊∙ 12 →∙ Ω (S₊∙ 3)) →
        ∣ f ∘∙ suspFun∙ (fst N.right-base) ∣₂ ≡ 1π' 19
      left f = cong (fst post) (cong ∣_∣₂ (Pre.With.to-normal N.right-base))
        ∙ isoFunInjective (fst (L.Source.adj 18)) _ _ (zero ∙ sym (pres1 (snd A)))
        where
        post : GroupHom D (π'Gr 18 (Ω (S₊∙ 3)))
        post = π'∘∙Hom 18 f
        g : GroupHom D G
        g = compGroupHom post A
        u : fst G
        u = fst g ∣ N.right ∣₂
        order : Period 2 G u
        order = send {n = 2} g ∣ N.right ∣₂ (sym (target-degree N.right-base 2) ∙ N.right-zero)
        triple : Period 3 G u
        triple = cong (pos 3 ℤ[ G ]·_) (cong (fst g) (sym eight)
          ∙ homPresℤ· g _ (pos 8)) ∙ sym (multiply G v 3 8)
          ∙ multiply G v 2 12 ∙ cong (pos 2 ℤ[ G ]·_) (exponent v) ∙ rUnitℤ· G (pos 2)
          where
          v : fst G
          v = fst g (fst E ∣ σ₂ 2 ∣₂)
        zero : u ≡ 1π' 20
        zero = sym (snd (inverse 2 3 1 1 refl) G u order)
          ∙ cong (pos 1 ℤ[ G ]·_) triple ∙ rUnitℤ· G (pos 1)

    module For (f : S₊∙ 11 →∙ Ω (S₊∙ 3)) where
      module B = Toda.Bracket f d N.right-base using (Candidate; from-choices)
      module C = Change.For f d N.right-base
      module Order = MooreBracketPeriod.On (S₊∙ 3) f N.right-base

      abstract
        choose : Period 2 U ∣ f ∣₂ → B.Candidate
        choose p = S.rec set (λ q → T.rec→Set set (λ r → B.from-choices (r , q))
          (λ r s → Σ≡Prop (λ _ → T.squash₁)
            (C.left-variation r s q (left (C.left-difference r s))))
          (Iso.fun S.PathIdTrunc₀Iso (source-degree 10 2 f ∙ p))) right
          where
          set : isSet B.Candidate
          set = isSetΣSndProp S.squash₂ (λ _ → T.squash₁)

      module Compare (h : James) where
        module P = Natural.Post h f d N.right-base using (class-map; member)
        abstract
          value : ∣ h ∘∙ f ∣₂ ≡ fst (L.Target.down 10) V.u →
            (z : B.Candidate) → fst (L.H h 18) (fst A (fst z)) ≡ Mark.y
          value e (x , m) = cong (fst (L.Target.up 18))
            (cong (fst (π'∘∙Hom 18 h)) (Iso.ret (fst (L.Source.adj 18)) x))
            ∙ sym (Mark.unique (fst w) (Axis.At.marked w))
            where
            w : Witness
            w = lifted (h ∘∙ f) e (P.class-map x) (P.member x m)

    H = λ (h : James) → π'∘∙Hom 10 h

    Marked : fst U → Type₀
    Marked f = Σ[ z ∈ fst G ] Period 2 G z ×
      ((h : James) → fst (H h) f ≡ fst (L.Target.down 10) V.u → fst (L.H h 18) z ≡ Mark.y)

    abstract
      obtain : (f : fst U) → Period 2 U f → Marked f
      obtain = S.elim (λ _ → isSetΠ λ _ → isSetΣSndProp S.squash₂ λ _ →
        isProp× (S.squash₂ _ _) (isPropΠ λ _ → isPropΠ λ _ → S.squash₂ _ _))
        λ f p → let z = For.choose f p in fst A (fst z) ,
          send {n = 2} A (fst z) (For.Order.period f FifthBracketInput.test (fst z) (snd z)) ,
          λ h e → For.Compare.value f h e z

    result = obtain (fst (L.Source.down 10) m) two

  z : fst G
  z = fst result

  abstract
    order : Period 2 G z
    order = fst (snd result)

    hopf : (h : James) → Agreement h → fst (L.H h 18) z ≡ Mark.y
    hopf h a = snd (snd result) h
      (sym (Iso.ret (fst (L.Target.adj 10)) _) ∙ cong (fst (L.Target.down 10)) (reads h a))

module Coordinates where
  -- A homomorphism out of three cyclic factors is determined by the three
  -- generator images. Thus auxiliary choices used only to prove that a
  -- marked chart exists can be forgotten by propositional elimination.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Equiv using (equivEq)
  open import Cubical.Data.Nat using (ℕ)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Sigma using (≡-×)
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.DirProd using (DirProd)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv; GroupHom)
  open import Cubical.Algebra.Group.MorphismProperties using
    (makeIsGroupHom; compGroupHom; GroupEquiv→GroupHom; GroupEquiv≡)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import StemSeven.Cyclic120 using (module Chart)
  open import TwoCyclicMarks using (module Cyclic; module Pair)
  open IsGroupHom

  module Triple (m n k : ℕ) where
    private
      module A = Cyclic m using (module C; agree; group)
      module B = Pair n k using (P; agree; left; right)
      module X = GroupStr (snd A.group)
      module Y = GroupStr (snd B.P)
    P = DirProd A.group B.P

    private
      l : GroupHom A.group P
      l = (λ x → x , Y.1g) , makeIsGroupHom λ _ _ → ≡-× refl (sym (Y.·IdR _))
      r : GroupHom B.P P
      r = (λ y → X.1g , y) , makeIsGroupHom λ _ _ → ≡-× (sym (X.·IdR _)) refl

    first second third : fst P
    first = fst l A.C.generator
    second = fst r B.left
    third = fst r B.right

    abstract
      agree : {G : Group₀} (f g : GroupHom P G) →
        fst f first ≡ fst g first → fst f second ≡ fst g second → fst f third ≡ fst g third →
        (u : fst P) → fst f u ≡ fst g u
      agree {G} f g p q s (x , y) = expand f ∙ cong₂ (GroupStr._·_ (snd G))
        (A.agree (compGroupHom l f) (compGroupHom l g) p x)
        (B.agree (compGroupHom r f) (compGroupHom r g) q s y) ∙ sym (expand g)
        where
        expand : (h : GroupHom P G) → fst h (x , y) ≡ GroupStr._·_ (snd G) (fst h (fst l x)) (fst h (fst r y))
        expand h = cong (fst h) (sym (≡-× (X.·IdR x) (Y.·IdL y))) ∙ pres· (snd h) (fst l x) (fst r y)

      unique : {G : Group₀} (e d : GroupEquiv P G) →
        fst (fst e) first ≡ fst (fst d) first → fst (fst e) second ≡ fst (fst d) second →
        fst (fst e) third ≡ fst (fst d) third → e ≡ d
      unique e d p q s = GroupEquiv≡ (equivEq (funExt
        (agree (GroupEquiv→GroupHom e) (GroupEquiv→GroupHom d) p q s)))

-- The two James lifts and the second kernel letter determine
-- the binary chart. The ternary coordinate is α₂(3) β₁(10).
-- Descent through the two Hopf fibrations supplies S² and S⁴.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (fzero; fone)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; GroupEquivDirProd)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import StemSeven.TorsionTransfer using (inverse)
import StemSeven.CoprimeSplit as CRT
open import ThirteenLow using (module Hopf)
open import UnstableClient using (quaternionic)
open Coordinates using (module Triple)
open import JamesTest using (James; Agreement)
open import FifteenFifthBracket using (Witness; exists)
open import SeventeenJamesKernel using (c; axes)
open import SeventeenSuspension using (G)
open import SplitKernel using (e₁; e₂)
open import KleinByKlein using (Model)
open import SeventeenThirdBinary using (module Bit; module On)
open import SeventeenThirdIntegral using (P; Q; exponent)
open import FourteenSelected using (twenty-one-seven)
import ReflectingJamesReadout as James
import FifteenFifthBinary as Axis
import FifteenFifthMarked as Mark
import SeventeenFirstMarked as First
module Second = SeventeenSecondMarked
import SeventeenThirdTernaryMark as Third
open IsGroupHom

private
  module A = GroupStr (snd G)
  module M = CRT.On G c using (module Split; full)
  module E = M.Split 4 3 (inverse 4 3 3 2 refl) using (equivalence)
  module B = Triple 3 1 1 using (first; second; third; unique)
  Charts = GroupEquiv Model Bit.group
  Marked : Charts → Type₀
  Marked b = (fst (fst (fst b) B.first) ≡ First.y)
    × (fst (fst (fst b) B.second) ≡ Second.z)
    × (fst (fst (fst b) B.third) ≡ fst axes e₂)
    × (fst (fst (fst b) ((2 , tt) , fzero , fzero)) ≡ fst axes e₁)
  Choice = Σ Charts Marked

  abstract
    unique : isProp Choice
    unique (b , t , u , v , w) (b′ , t′ , u′ , v′ , w′) = Σ≡Prop
      (λ _ → isProp× (ST.squash₂ _ _) (isProp× (ST.squash₂ _ _)
        (isProp× (ST.squash₂ _ _) (ST.squash₂ _ _))))
      (B.unique b b′ (kerGroup≡ Bit.scale (t ∙ sym t′)) (kerGroup≡ Bit.scale (u ∙ sym u′))
        (kerGroup≡ Bit.scale (v ∙ sym v′)))

  module At (p : Agreement James.james) (w : Witness) where
    module L = On.Basis.Chart James.james p w First.y Second.z (First.hopf James.james p)
      (Second.hopf James.james p ∙ Mark.unique (fst w) (Axis.At.marked w)) First.twice Second.order
      using (chart; first-axis; half-axis; last-axis; second-axis)

    basis : Choice
    basis = L.chart , L.first-axis , L.second-axis , L.last-axis , L.half-axis

  chosen : Choice
  chosen = T.rec2 unique At.basis James.comparison exists

binary : Charts
binary = fst chosen

twenty-three : GroupEquiv P G
twenty-three = compGroupEquiv (CRT.product binary Third.chart) (compGroupEquiv E.equivalence (M.full 12 exponent))

twenty-two : GroupEquiv P (π'Gr 19 (S₊∙ 2))
twenty-two = compGroupEquiv twenty-three (Hopf.chart 17)

twenty-one-four : GroupEquiv Q (π'Gr 20 (S₊∙ 4))
twenty-one-four = compGroupEquiv (GroupEquivDirProd twenty-one-seven twenty-three) (quaternionic 19)

abstract
  include : (i : fst Model) → fst (fst twenty-three) (i , fzero) ≡ fst (fst (fst binary) i)
  include i = cong (fst (fst (fst binary) i) A.·_) (cong fst (pres1 (snd Third.chart))) ∙ A.·IdR _

  first : fst (fst twenty-three) ((fone , fzero , fzero) , fzero) ≡ First.y
  first = include B.first ∙ fst (snd chosen)

  second : fst (fst twenty-three) ((fzero , fone , fzero) , fzero) ≡ Second.z
  second = include B.second ∙ fst (snd (snd chosen))

  third : fst (fst twenty-three) ((fzero , fzero , fone) , fzero) ≡ fst axes e₂
  third = include B.third ∙ fst (snd (snd (snd chosen)))

  half : fst (fst twenty-three) (((2 , tt) , fzero , fzero) , fzero) ≡ fst axes e₁
  half = include _ ∙ snd (snd (snd (snd chosen)))

  ternary : fst (fst twenty-three) ((fzero , fzero , fzero) , fone) ≡ Third.value
  ternary = cong (A._· fst (fst (fst Third.chart) fone)) (cong fst (pres1 (snd binary)))
    ∙ A.·IdL _ ∙ Third.one
