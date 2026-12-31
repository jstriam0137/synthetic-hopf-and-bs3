{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SeventeenCubicRise where

-- Propagate divisibility by three from π₂₄(S⁷) to the seventeenth
-- stable stem, avoiding any assumption on binary extensions.

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T

private module SeventeenCubicMiddle where
  -- The two James maps needed on S⁶ and S⁷ supply the next two
  -- divisibility results from the image of E² on S⁵.

  open import Cubical.HITs.Sn.Base using (S₊∙)

  private module SeventhCubicDivision where
    -- Transfer divisibility from the two-letter stage first to the
    -- third James fibre and then to the full loop space.
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.HLevels using (isContrRetract)
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Homotopy.Loopspace using (Ω)
    open import Cubical.Homotopy.Connected using (isConnectedSubtr)
    open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
    open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupHom)
    open import StemSeven.JamesStage using () renaming (module Six to M)
    open import SevenFibreHopf using (module Adj)
    open import RelativeMultiple using (Divisible)
    open import PrimaryVanishing using (Free)
    open import FibreCohomology using (down)
    open import LoopDetection using (Mod)
    open import SeventhCubicInvariant using (James; Agreement; exists)
    open import SeventhCubicFibre using (Over)
    import SeventhCubicFibre as Bridge
    import JamesImageDivision
    import ScalarDivision

    module V = M.InDegree 22
    G = π'Gr 23 (S₊∙ 7)
    c = π'-comm 22 {A = S₊∙ 7}
    module D = ScalarDivision.At G c 3
    Image = (x : fst (π'Gr 22 M.stage)) → D.Has (fst V.realize x)

    module At (previous : Free 3 (π'Gr 21 M.stage))
      (target : isContr (fst (π'Gr 23 (S₊∙ 19)))) (stage : Image) where
      private
        module A = Adj (S₊∙ 18)
        r = GroupIso→GroupHom V.adj

        module On (h : James) (a : Agreement h) (s : Over h) (e : Bridge.On.Base h a s) where
          module B = Bridge.On.By h a s e
          module K = Bridge.At h a s
          module F = B.F
          module I = JamesImageDivision.At.Via 18 3 h B.j c r

          abstract
            through : Mod 3 B.Q.fib 22
            through A k = down A 22 (down A 23 (down A 24 (down A 25 (down A 26
              (K.full (pt F.fib) A k)))))

            target' : isContr (fst (π'Gr 22 (Ω (S₊∙ 19))))
            target' = isContrRetract (Iso.fun (fst (A.adj 22))) (Iso.inv (fst (A.adj 22)))
              (Iso.ret (fst (A.adj 22))) target

            sphere : Divisible 3 G
            sphere x = subst D.Has (Iso.sec (fst V.adj) x)
              (I.divide (isConnectedSubtr 4 1 (K.covers (pt F.fib))) through
                (λ z t _ → previous z t) 1 1 0 refl (λ _ → isContr→isProp target' _ _)
                (λ v → subst D.Has (cong (fst r) (sym (B.same 22 v))) (stage v))
                (Iso.inv (fst V.adj) x))

      abstract
        divide : Divisible 3 G
        divide x = T.rec T.squash₁ (λ { (h , a) → T.rec T.squash₁
          (λ { (s , e) → On.sphere h a s e x }) (Bridge.On.marked h a) }) exists

  private module SeventhStageDivision where
    -- The boundary of a class at the two-letter stage on S⁶ has
    -- order dividing 896. This leaves only the first stage at three.
    open import Cubical.Data.Int.Base using (pos)
    import Cubical.HITs.SetTruncation as S
    open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'-comm)
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
    open import Cubical.Algebra.Group.Base using (Group₀)
    open import StemSeven.TorsionTransfer using (Comm)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer)
    open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
    open import StemThree.TwoPrimaryReadout using (multiply)
    open import ThreeByThree using (send; Period)
    open import RelativeMultiple using (Killed)
    open import SixthRimProjection using (module L; module D; module M; module Column; one)
    open import SixthRimNext using (twenty-two; V)
    import SixthRimProjection as Rim
    import ScalarDivision
    open IsGroupHom

    module P = Column 20
    module Q = Column 21
    X = π'Gr 21 (S₊∙ 5)
    Z = π'Gr 22 M.stage
    E = suspMapπ'Hom {A = S₊∙ 5} 21
    d = M.Q.B→fib 21

    module At (zero : isContr (π' 12 (S₊∙ 7)))
        (ten : Killed 2 (π'Gr 9 (S₊∙ 5))) (thirteen : Killed 2 (π'Gr 12 (S₊∙ 7)))
        (six : Killed 2 (π'Gr 22 (S₊∙ 17))) (last : Killed 2 Q.B)
        (cover : (y : fst P.B) → isInIm P.E (pos 56 ℤ[ P.B ]· y))
        (h : L.James) (hit : isInIm (L.H h 9) (pos 2 ℤ[ D.B ]· one))
        (exact : (x : fst Q.A) → isInKer (L.H h 21) x → isInIm E x) where
      private
        module A = Rim.On h zero hit 20
        abstract
          kernel : (v : fst P.B) → isInKer P.w v → Period 112 P.B v
          kernel v t = multiply P.B v 2 56 ∙ A.kernel _ (cover v)
            (homPresℤ· A.p₂ v (pos 56) ∙ cong (pos 56 ℤ[ P.B ]·_)
              (cong (fst (L.H h 20)) t ∙ pres1 (snd (L.H h 20))) ∙ rUnitℤ· P.B (pos 56))

          boundary : (x : fst Z) → Period 896 V (fst d x)
          boundary x = multiply V _ 112 8 ∙ T.rec (S.squash₂ _ _) (λ { (v , t) →
            cong (pos 112 ℤ[ V ]·_) (sym t) ∙ send {n = 112} P.r v (kernel v
              (cong (fst P.p) t ∙ homPresℤ· P.p (fst d x) (pos 8)
                ∙ cong (pos 8 ℤ[ P.A ]·_) (M.Q.Im-B→fib⊂Ker-fib→A 21 (fst d x) T.∣ x , refl ∣₁)
                ∙ rUnitℤ· P.A (pos 8))) }) (twenty-two six thirteen ten (fst d x))

      module To {G : Group₀} (c : Comm G) (r : GroupHom Z G) where
        module S₀ = ScalarDivision.At G c 3
        private
          u = compGroupHom Q.j r
        abstract
          middle : ((x : fst X) → S₀.Has (fst u (fst E x))) →
            (v : fst Q.A) → S₀.Has (fst u v)
          middle b = S₀.through E (L.H h 21) exact 2 2 1 refl last u b

          stage : ((x : fst X) → S₀.Has (fst u (fst E x))) →
            (v : fst Z) → S₀.Has (fst r v)
          stage b x = S₀.drop 896 2 597 refl (fst r x) (T.rec T.squash₁
            (λ { (v , t) → subst S₀.Has (cong (fst r) t ∙ homPresℤ· r x (pos 896)) (middle b v) })
            (M.Q.Ker-B→fib⊂Im-A→B 21 _ (homPresℤ· d x (pos 896) ∙ boundary x)))

  open import Cubical.Homotopy.Group.Base using (π'Gr)
  open import StableStems.Vanishing using (fifth-stem)
  open import StemSeven.TorsionTransfer using (inverse)
  open import StemSeven.Cyclic120 using (module Chart)
  open import UnstableClient using (ten-five; thirteen-seven)
  open import MarkedSixth using (sixth-stem)
  open import ChosenCharts using (module All)
  open import RimProjection using (complete)
  open import SeventhJamesInputs using (cover)
  open import TwelfthStable using (nonzero)
  open import RelativeMultiple using (Divisible)
  open SeventhStageDivision using (module At; Z; X; E)
  import SeventeenFifthImage as Five
  import TwelfthUpperCharts
  import WordTransfer
  import WordTestTen
  import SixJames
  import SixthExtendedGap
  import SeventhStageComplete as Previous

  private
    module A = All complete
    abstract
      lift-eleven : SixthExtendedGap.Cover
      lift-eleven = cover A.twenty-two-eleven (WordTransfer.On.By.transfer 6 9
        (WordTestTen.general 9 (inverse 9 2 5 1 refl)))

    module By (h : SixJames.James) (p : SixJames.Agreement h) where
      module V = SixthExtendedGap.On h p
      module Result = At (fifth-stem 0)
        (Chart.period 1 _ ten-five) (Chart.period 1 _ thirteen-seven)
        (Chart.period 1 _ (sixth-stem 9)) (Chart.period 1 _ (TwelfthUpperCharts.At.eleven nonzero))
        lift-eleven h V.twice V.Exact₂₂.exact

      module Seven = Result.To Five.c SeventhCubicDivision.V.realize

  module From (five : Five.Test) where
    private
      module V = SeventhCubicDivision.V
      module D = SeventhCubicDivision.D
    abstract
      stage : SeventhCubicDivision.Image
      stage x = T.rec T.squash₁ (λ { (h , p) → By.Seven.stage h p
        (λ v → subst D.Has (sym (V.realize-bottom (fst E v))) (five v)) x }) SixJames.extension

      seven : Divisible 3 (π'Gr 23 (S₊∙ 7))
      seven = SeventhCubicDivision.At.divide Previous.vanishes (fifth-stem 12) stage

private module SeventeenEntrance where
  -- The comparison has zero correction in degree 24, and H₂ has
  -- binary image. Thus every double in π₂₆(S⁹) is a suspension.
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.Homotopy.Loopspace using (Ω)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
  open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; isInIm)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupIso→GroupEquiv; invGroupIso)
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
  open import RelativeMultiple using (Killed; Divisible)
  open import PeriodCharts using (along)
  open import EightLetterComparison using (James; Agreement)
  open import EightLetterFibre using (X)
  import EightLetterFibre
  import EightLetterGap
  import EighthTernaryComparison as Previous
  import ScalarDivision

  Y = π'Gr 25 (S₊∙ 9)
  module D = ScalarDivision.At Y (π'-comm 24 {A = S₊∙ 9}) 3
  E = suspMapπ'Hom {A = X} 24

  module On (h : James) (p : Agreement h) where
    open EightLetterFibre.On h p using (module F; module G; j)
    open Previous.On h p using (module L; module K; module V)
    module H = L.With h j (λ _ → refl) 24

    module At (one : Killed 2 (π'Gr 22 (S₊∙ 22))) (two : Killed 2 (π'Gr 23 (S₊∙ 22)))
      (chart : T.∥ GroupEquiv (ℤGroup/ 3) (π'Gr 21 G.fib) ∥₁)
      (high : Killed 2 (π'Gr 25 (S₊∙ 17))) where
      private
        module C = EightLetterGap.Given.On one two h p
        A = π'Gr 24 (Ω (S₊∙ 9))

        abstract
          first : (x : fst A) → isInIm H.project (pos 2 ℤ[ A ]· x)
          first x = F.Ker-A→B⊂Im-fib→A 24 _ (homPresℤ· (F.A→B 24) x (pos 2)
            ∙ along 2 (GroupIso→GroupEquiv (invGroupIso (L.Target.adj 24))) high _)

      abstract
        doubles : (x : fst Y) → isInIm E (pos 2 ℤ[ Y ]· x)
        doubles x = T.rec T.squash₁ (λ { (v , t) → T.map
          (λ { (w , e) → w , H.square w
            ∙ cong (fst (L.Source.up 24)) (cong (fst H.project) e ∙ t)
            ∙ homPresℤ· (L.Source.up 24) _ (pos 2)
            ∙ cong (pos 2 ℤ[ Y ]·_) (Iso.sec H.adj x) })
          (G.Ker-B→fib⊂Im-A→B 23 v (isContr→isProp (C.gap chart) _ _)) })
          (first (Iso.inv H.adj x))

        divide : ((x : fst (π'Gr 24 X)) → D.Has (fst E x)) → Divisible 3 Y
        divide initial x = D.drop 2 2 1 refl x (T.rec T.squash₁ (λ { (v , t) →
          subst D.Has t (initial v) }) (doubles x))

open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.Morphisms using (isInIm)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import RelativeMultiple using (Killed; Divisible)
open import StemSeven.TorsionTransfer using (inverse)
open import StemSeven.Cyclic120 using (module Chart)
open import StableStems.ClassicalLow using (first)
open import StableStems.SeventhRange using (seventh-stem)
open import StableSecond using (second-stem)
open import ChosenCharts using (C; K; P; module All)
open import RimProjection using (complete)
open import PeriodCharts using (along; both; period)
open import BS3OctonionicProjection using (projection)
open import FifteenNinth using (correction)
import EightLetterComparison as J
import OctonionicSplitting as Oct

import SeventeenFifthImage
import SeventeenOctonionic

import SixteenCubic as L
import OddRise17

private
  module Gate (h : J.James) (p : J.Agreement h) = SeventeenEntrance.On.At h p
    (Chart.period 1 _ (first 19)) (Chart.period 1 _ (second-stem 18)) (correction h p)

  module A = All complete
  abstract
    klein : Killed 2 K
    klein = both {C 2} {C 2} 2 (period 1 1) (period 1 1)

    cube : Killed 2 P
    cube = both {C 2} {K} 2 (period 1 1) klein

    previous : OddRise17.Lower 3
    previous = record
      { nine = L.nine
      ; eleven = L.eleven
      ; thirteen = L.thirteen
      ; fifteen = L.fifteen
      ; seventeen = L.seventeen
      }

module At (seven : Divisible 3 (π'Gr 23 (S₊∙ 7))) where
  private
    module S = SeventeenOctonionic.At.By projection (Oct.splitting 23) (Oct.formula 23)
      (along 240 (seventh-stem 0) (period 239 1)) seven

  private module O = SeventeenOctonionic.At projection
  E² = compGroupHom O.E O.E'

  abstract
    doubles : (x : fst O.A.Y) → isInIm O.E' (pos 2 ℤ[ O.A.Y ]· x)
    doubles x = T.rec T.squash₁ (λ { (h , p) → Gate.doubles h p
      (along 2 (A.nine 6) cube) x }) J.extension

    twelvefold : Killed 6 O.A.Z → (x : fst O.A.Y) → isInIm E² (pos 12 ℤ[ O.A.Y ]· x)
    twelvefold small x = T.rec T.squash₁ (λ { (v , t) → T.map
      (λ { (w , q) → w , cong (fst O.E') q ∙ homPresℤ· O.E' v (pos 6)
        ∙ cong (pos 6 ℤ[ O.A.Y ]·_) t ∙ sym (multiply O.A.Y x 6 2) }) (S.sixfold small v) }) (doubles x)

    nine : Divisible 3 (π'Gr 25 (S₊∙ 9))
    nine x = T.rec T.squash₁ (λ { (h , p) → Gate.divide h p
      (along 2 (A.nine 6) cube) S.suspended x }) J.extension

  open OddRise17.At 3 (inverse 3 2 2 1 refl) previous nine public

module From (five : SeventeenFifthImage.Test) where
  open SeventeenCubicMiddle.From five public
  open At seven public
