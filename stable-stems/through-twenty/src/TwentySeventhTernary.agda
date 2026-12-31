{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TwentySeventhTernary where

-- Only the suspended coordinate of the sixth sphere survives to
-- π₂₇(S⁷) at three. The cubic boundary and its source in the
-- next degree are both binary.

open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import MultipleLift using (Divides)

private module TwentySeventhEntry where
  -- The Hopf map detects the projected rim on the ternary line
  -- of π₂₆(S¹¹). Replace the James commutator coordinate by that
  -- rim and descend to the second James stage.

  open import Cubical.Foundations.Prelude
  open import CyclicStabilization using (combine)

  private module TernaryComplement where
    -- When the second ternary coordinate is cyclic, any complementary
    -- class detected by H serves as the axis to be killed. A bound on
    -- the exponent permits the same test modulo triples.

    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; makeIsGroupHom)
    open import StemSeven.TorsionTransfer using (Comm; module Torsion)
    import TorsionLifts

    private module ComplementDivision where
      -- Suppose E and g supply the two coordinates in A. The projection
      -- j kills a different complement w, and H detects it modulo p.
      -- A lifting square for (E,g) then descends to jE when the order-p
      -- axis of g can be corrected in the quotient.

      open import Cubical.Data.Nat using (ℕ; suc)
      open import Cubical.Data.Sigma using (_×_)
      open import Cubical.Algebra.Group.DirProd using (DirProd)
      open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer)
      open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
      open import ThreeByThree using (send; Period)
      open IsGroupHom

      module At (p : ℕ) {X B A Z : Group₀} (x₀ : Comm X) (c : Comm A) (b₀ : Comm B)
          (E : GroupHom X A) (g w : GroupHom B A) (H : GroupHom A B) (j : GroupHom A Z)
          (square : Divides p (combine c E g))
          (zero : (x : fst X) → isInKer H (fst E x))
          (die : (b : fst B) → isInKer j (fst w b)) where
        f = compGroupHom E j
        proj = compGroupHom w H
        private
          module X = GroupStr (snd X)
          module A = GroupStr (snd A)
          module B = GroupStr (snd B)
          module Z = GroupStr (snd Z)
          l' : GroupHom (DirProd X B) X
          l' = fst , makeIsGroupHom (λ _ _ → refl)
          r' : GroupHom (DirProd X B) B
          r' = snd , makeIsGroupHom (λ _ _ → refl)
          P = Torsion.scale A c p
          Q = Torsion.scale B b₀ p
          R = Torsion.scale X x₀ p

        module Exact
          (reflect : (b : fst B) → isInIm Q (fst proj b) → isInIm Q b)
          (axis : (b : fst B) → Period p B b → TorsionLifts.Lift p f (fst j (fst g b)))
          (project : (a : fst A) → isInKer j a → isInIm w (pos (suc p) ℤ[ A ]· a))
          (saturate : (y : fst Z) → isInIm j (pos p ℤ[ Z ]· y) → isInIm j y) where
          private
            abstract
              correct : (a : fst A) → isInKer j a → isInIm Q (fst H a) →
                T.∥ Σ[ t ∈ fst A ] (fst P t ≡ a) × isInKer j t ∥₁
              correct a k r = T.rec T.squash₁ (λ { (b , e) → T.map
                (λ { (v , t) → fst w v A.· A.inv a ,
                  pres· (snd P) _ _ ∙ cong₂ A._·_ (sym (homPresℤ· w v (pos p)) ∙ cong (fst w) t ∙ e)
                    (presinv (snd P) a) ∙ sym (A.·Assoc _ _ _) ∙ cong (a A.·_) (A.·InvR _) ∙ A.·IdR _ ,
                  pres· (snd j) _ _ ∙ cong₂ Z._·_ (die v) (presinv (snd j) _ ∙ cong Z.inv k)
                    ∙ Z.·InvR _ })
                (reflect b (T.map (λ { (u , l) → pos (suc p) ℤ[ B ]· u ,
                  homPresℤ· Q u (pos (suc p)) ∙ cong (pos (suc p) ℤ[ B ]·_) l
                    ∙ sym (homPresℤ· H a (pos (suc p))) ∙ sym (cong (fst H) e) }) r)) })
                  (project a k)

              recover : (x : fst X) (y : fst Z) (z : fst A) → fst j z ≡ y → fst P z ≡ fst E x →
                T.∥ Σ[ u ∈ fst X ] (fst R u ≡ x) × (fst f u ≡ y) ∥₁
              recover x y z r e = T.rec T.squash₁ (λ { ((u , b) , t , d) → T.map
                (λ { (v , a , l) → u X.· v , pres· (snd R) _ _
                  ∙ cong₂ X._·_ (sym (homPresℤ· l' (u , b) (pos p)) ∙ cong fst t) a ∙ X.·IdR _ ,
                  pres· (snd f) _ _ ∙ cong (fst f u Z.·_) l ∙ sym (pres· (snd j) _ _)
                    ∙ cong (fst j) d ∙ r }) (axis b (sym (homPresℤ· r' (u , b) (pos p)) ∙ cong snd t)) })
                  (square (x , B.1g) z (e ∙ sym (A.·IdR _) ∙ cong (fst E x A.·_) (sym (pres1 (snd g)))))

          abstract
            descend : Divides p f
            descend x y e = T.rec T.squash₁ (λ { (z , a) → T.rec T.squash₁ (λ { (t , h , k) →
              recover x y (t A.· z) (pres· (snd j) _ _ ∙ cong₂ Z._·_ k a ∙ Z.·IdL _)
                (pres· (snd P) _ _ ∙ cong (A._· fst P z) h ∙ sym (A.·Assoc _ _ _)
                  ∙ cong (fst E x A.·_) (A.·InvL _) ∙ A.·IdR _) })
              (correct (fst E x A.· A.inv (fst P z))
                (pres· (snd j) _ _ ∙ cong (fst f x Z.·_) (presinv (snd j) _
                  ∙ cong Z.inv (homPresℤ· j z (pos p) ∙ cong (pos p ℤ[ Z ]·_) a ∙ e)) ∙ Z.·InvR _)
                T.∣ B.inv (fst H z) , presinv (snd Q) _ ∙ cong B.inv (sym (homPresℤ· H z (pos p)))
                  ∙ sym (presinv (snd H) _) ∙ sym (B.·IdL _) ∙ cong (B._· fst H (A.inv (fst P z))) (sym (zero x))
                  ∙ sym (pres· (snd H) _ _) ∣₁) }) (saturate y T.∣ fst E x , sym e ∣₁)

    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Data.Nat using (ℕ; suc; _·_; snotz)
    open import Cubical.Relation.Nullary using (¬_)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; isInIm; isInKer)
    open import Cubical.Algebra.Group.Properties using (module GroupTheory)
    open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
    open import StemSeven.Cyclic120 using (module Chart)
    open import StemThree.TwoPrimaryReadout using (multiply)
    open import RelativeMultiple using (Killed)
    open import ThreeByThree using (send; Period; Reflects)
    open import ChosenCharts using (C)
    import TernaryRelativeSpan
    import ScalarDivision

    open IsGroupHom

    module Test (p : ℕ) {B : Group₀} (c : Comm B) (d : GroupHom B B) (reflect : Reflects p d)
        (m i k : ℕ) (u : i · m ≡ suc (p · k)) (bound : Killed (p · m) B) where
      private module U = ScalarDivision.At B c p
      abstract
        detects : (b : fst B) → U.Has (fst d b) → U.Has b
        detects b a = U.drop m i k u b (T.map (λ { (v , t) → GroupStr.1g (snd B) ,
            pres1 (snd U.P) ∙ sym (reflect (U.times m b) (sym (multiply B b p m) ∙ bound b)
              (homPresℤ· d b (pos m) ∙ cong (U.times m) (sym t)
                ∙ sym (homPresℤ· U.P v (pos m)) ∙ sym (multiply B v p m) ∙ bound v)) }) a)

    module At {X B A Z : Group₀} (x₀ : Comm X) (c : Comm A) (b₀ : Comm B)
        (E : GroupHom X A) (g w : GroupHom B A) (H : GroupHom A B) (j : GroupHom A Z)
        (square : Divides 3 (combine c E g))
        (zero : (x : fst X) → isInKer H (fst E x))
        (die : (b : fst B) → isInKer j (fst w b))
        (chart : GroupEquiv (C 3) (Torsion.group B b₀ 3))
        (reflect : Reflects 3 (compGroupHom w H)) where
      module D = ComplementDivision.At 3 x₀ c b₀ E g w H j square zero die
      private
        module X = GroupStr (snd X)
        module A = GroupStr (snd A)
        module B = GroupStr (snd B)
        module Z = GroupStr (snd Z)
        module T₃ = Torsion B b₀ 3 using (group; scale)
        module K = GroupStr (snd T₃.group)
        module L = Chart 2 T₃.group chart
        module R = TernaryRelativeSpan.Cyclic T₃.group using (module At)
        P = Torsion.scale X x₀ 3
        i : GroupHom T₃.group B
        i = fst , makeIsGroupHom λ _ _ → refl
        t = fst L.generator
        u = fst D.f

        abstract
          live : ¬ (t ≡ B.1g)
          live e = snotz (L.detect 1 (K.·IdR _ ∙ kerGroup≡ T₃.scale e))

          spans : (b : fst B) → Period 3 B b → ¬ (b ≡ B.1g) → (v : fst B) → Period 3 B v →
            T.∥ Σ[ n ∈ ℕ ] pos n ℤ[ B ]· b ≡ v ∥₁
          spans b r h v s = T.map (λ { (n , a) → n , sym (homPresℤ· i (b , r) (pos n)) ∙ cong fst a })
            (R.At.change L.generator (L.period _) (b , r) (λ q → h (cong fst q))
              (λ z → T.∣ _ , L.generates z ∣₁) (v , s))

        module Pair (a : fst X) (b : fst B) (l : Period 3 X a) (r : Period 3 B b)
            (e : fst E a A.· fst g b ≡ fst w t) where
          abstract
            right : ¬ (b ≡ B.1g)
            right q = live (reflect t (snd L.generator)
              (cong (fst H) (sym e ∙ cong (fst E a A.·_) (cong (fst g) q ∙ pres1 (snd g))
                ∙ A.·IdR _) ∙ zero a))

            cancel : u (X.inv a) ≡ fst j (fst g b)
            cancel = presinv (snd D.f) a ∙ sym (GroupTheory.invUniqueR Z
              (sym (pres· (snd j) _ _) ∙ cong (fst j) e ∙ die t))

            multiple : (v : fst B) → Period 3 B v → TorsionLifts.Lift 3 D.f (fst j (fst g v))
            multiple v s = T.map (λ { (n , d) → pos n ℤ[ X ]· X.inv a ,
                homPresℤ· P (X.inv a) (pos n) ∙ cong (pos n ℤ[ X ]·_)
                  (presinv (snd P) a ∙ cong X.inv l ∙ GroupTheory.inv1g X) ∙ rUnitℤ· X (pos n) ,
                homPresℤ· D.f (X.inv a) (pos n) ∙ cong (pos n ℤ[ Z ]·_) cancel
                  ∙ sym (homPresℤ· (compGroupHom g j) b (pos n)) ∙ cong (fst j ∘ fst g) d })
              (spans b r right v s)

      abstract
        axis : (v : fst B) → Period 3 B v → TorsionLifts.Lift 3 D.f (fst j (fst g v))
        axis v s = T.rec T.squash₁ (λ { ((a , b) , r , e) →
          Pair.multiple a b (cong fst r) (cong snd r) e v s })
          (TorsionLifts.lift (combine c E g) 3 square _ (send {n = 3} w t (snd L.generator)))

  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.HITs.SetTruncation using (squash₂)
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'-comm)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv; GroupHom; isInIm; isInKer)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import StemSeven.TorsionTransfer using (inverse; module Torsion)
  open import RelativeMultiple using (Killed)
  open import ChosenCharts using (C)
  open import ThreeByThree using (send; Period; Reflects)
  open import PrimaryHeight using (cancel)
  open import SixthRimProjection using (module M; module Column; module L)
  import SixthRimProjection as Rim

  module P = Column 24 using (A; B; E; j; p; vanishes; w)
  open P using (A; B; w; j)
  F = M.Q.fib
  U = π'Gr 24 (S₊∙ 5)
  Z = π'Gr 25 M.stage
  E = suspMapπ'Hom {A = S₊∙ 5} 24
  c₅ = π'-comm 23 {A = S₊∙ 5}
  c₆ = π'-comm 24 {A = S₊∙ 6}
  c₁₁ = π'-comm 24 {A = S₊∙ 11}
  module Primary = Torsion B c₁₁ 3 using (group)

  module At
      (rim : (y : fst (π'Gr 25 F)) → isInIm w (pos 4 ℤ[ A ]· fst P.p y))
      (previous : Killed 128 (π'Gr 24 F))
      (high : Killed 240 B)
      (suspended : (b : fst B) → Period 3 B b → isInIm P.E b)
      (chart : GroupEquiv (C 3) Primary.group)
      (g : GroupHom B A) (sq : Divides 3 (combine c₆ E g)) where
    private
      d = M.Q.B→fib 24
      abstract
        project : (a : fst A) → isInKer j a → isInIm w (pos 4 ℤ[ A ]· a)
        project a k = T.rec T.squash₁ (λ { (v , t) →
          subst (λ u → isInIm w (pos 4 ℤ[ A ]· u)) t (rim v) }) (M.Q.Ker-A→B⊂Im-fib→A 25 a k)

        saturate : (y : fst Z) → isInIm j (pos 3 ℤ[ Z ]· y) → isInIm j y
        saturate y t = M.Q.Ker-B→fib⊂Im-A→B 24 y
          (cancel {π'Gr 24 F} 3 128 (inverse 3 128 2 85 refl) (fst d y)
            (sym (homPresℤ· d y (pos 3)) ∙ M.Q.Im-A→B⊂Ker-B→fib 24 _ t) (previous _))

    module On (h : L.James) (base : isContr (π' 12 (S₊∙ 7)))
        (hit : isInIm (L.H h 9) (pos 2 ℤ[ Rim.D.B ]· Rim.one))
        (zero : (x : fst U) → isInKer (L.H h 24) (fst E x)) where
      private
        module R = Rim.On h base hit 24 using (H; kernel; p₂)
        abstract
          reflect : Reflects 3 R.p₂
          reflect b t k = cancel {B} 3 2 (inverse 3 2 2 1 refl) b t
            (R.kernel b (suspended b t) k)
        module Axis = TernaryComplement.At c₅ c₆ c₁₁ E g w R.H j sq zero P.vanishes chart reflect
          using (module D; axis)
        module Test = TernaryComplement.Test 3 c₁₁ R.p₂ reflect 80 2 53 refl high
        module Descend = Axis.D.Exact Test.detects Axis.axis project saturate using (descend)

      square : Divides 3 (compGroupHom E j)
      square = Descend.descend

open import Cubical.Foundations.Prelude hiding (J)
import Cubical.HITs.SetTruncation
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv; isInIm)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (inverse; module Torsion)
open import StemSeven.Cyclic120 using (module Chart)
open import ThreeByThree using (Period; Reflects)
open import ChosenCharts using (C; K; P; _⊕_; module All)
open import RelativeMultiple using (Killed)
open import PeriodCharts using (period; along; both)
open import PrimaryHeight using (cancel)
open import PrimeTransfer using (module Along)
open import SeventhCubicInvariant using (James; Agreement; exists)
open import SeventhCubicFibre using (Over)
open import UnstableClient using (fourth-stem; fifth-stem; nine-five)
open import EighthClassification using (eighth-stem)
open import LowClassification using (thirteen-five)
open import FourteenSelected using (twenty-five-eleven)
import SeventhCubicFibre as Bridge
import TorsionLifts
import JamesPrimeStep
import TwentyFifthTernary as Lower
import TwentySixthTernary as Middle
import TwentySeventhRim as Rim

import SixthRimBase
import SixthRimPowers as Bounds
import SixthRimFifteen
import SixthRimProjection as Pr
import SixFourthFibre
import SixthHopfRange
import SixJames
import SixthTripleDivision
import SixthExponent
import TenthDescent
import FifteenMiddle
import FifteenNinth
import FifteenCubicMark
import OddGraph15
import RimProjection
open IsGroupHom

module A = JamesPrimeStep.At 4 23
E² = A.step
G = π'Gr 26 (S₊∙ 7)
comm = π'-comm 25 {A = S₊∙ 7}
module Primary = Torsion G comm 3

private
  module U = All RimProjection.complete
  module Right = Along 3 FifteenNinth.comm TwentySeventhEntry.c₁₁ (OddGraph15.E² 6)
    (OddGraph15.From9.lift 3 (inverse 3 2 2 1 refl)) FifteenNinth.reduced using (equivalence)
  module R = Rim.Assume Middle.reduced SixthExponent.annihilate SixthTripleDivision.sixth
    using (projected)

  abstract
    plane : Killed 2 K
    plane = both {C 2} {C 2} 2 (period 1 1) (period 1 1)

    cube : Killed 2 P
    cube = both {C 2} {K} 2 (period 1 1) plane

    previous : Killed 128 (π'Gr 24 TwentySeventhEntry.F)
    previous = Bounds.twenty-five
      (along 2 U.sixteen-seven (both {P} {C 2} 2 cube (period 1 1)))
      (Chart.period 1 _ thirteen-five) (along 2 (U.nine 6) cube)
      (along 16 twenty-five-eleven (both {C 16} {C 2} 16 (period 15 1) (period 1 8)))

    gap : Killed 4 (π'Gr 14 SixthRimBase.C)
    gap = SixthRimFifteen.gap
      (SixthRimBase.bottom (fifth-stem 0) (Chart.period 1 _ nine-five))
      (along 2 U.fourteen-five cube) TenthDescent.onto-seven

    projected : (y : fst Rim.R) → isInIm Rim.P.w (pos 4 ℤ[ Rim.P.A ]· fst Rim.P.p y)
    projected = R.projected (fourth-stem 5) (fifth-stem 4) gap

    period₁₁ : Killed 240 Rim.P.B
    period₁₁ x = T.rec (Cubical.HITs.SetTruncation.squash₂ _ _) (λ e →
      along 240 e (both {C 16 ⊕ C 2} {C 3 ⊕ C 5} 240
        (both {C 16} {C 2} 240 (period 15 15) (period 1 120))
        (both {C 3} {C 5} 240 (period 2 80) (period 4 48))) x) FifteenMiddle.twenty-six-eleven

    suspended : (b : fst Rim.P.B) → Period 3 Rim.P.B b → isInIm Rim.P.E b
    suspended b t = T.map (λ { (v , _ , p) → fst (suspMapπ'Hom {A = S₊∙ 9} 23) v , p })
      (TorsionLifts.lift (OddGraph15.E² 6) 3 (OddGraph15.From9.lift 3 (inverse 3 2 2 1 refl)) b t)

    before : Killed 2 (π'Gr 26 (S₊∙ 19))
    before = along 2 (eighth-stem 9) plane

    after : Killed 2 (π'Gr 27 (S₊∙ 19))
    after = along 2 (U.nine 8) cube

  module J = TwentySeventhEntry.At projected previous period₁₁ suspended
    (compGroupEquiv FifteenCubicMark.nine Right.equivalence) Middle.axis Middle.J.square

  module Six (h : SixJames.James) (p : SixJames.Agreement h) where
    module V = SixthHopfRange.On h p using (twice)
    module D = SixFourthFibre.On h p
    module L = Pr.L.With h D.D.j (λ _ → refl) 24
    module Test = J.On h (fifth-stem 0) V.twice L.annihilate

  abstract
    high : Divides 3 A.high
    high u v e = T.rec T.squash₁ (λ { (h , p) → Six.Test.square h p u v e }) SixJames.extension

module On (h : James) (a : Agreement h) (s : Over h) (b : Bridge.On.Base h a s) where
  module B = Bridge.On.By h a s b
  module Q = A.Over 17 h
  module Map = Q.ByMap B.j B.same using (square)

  abstract
    reflects : Reflects 3 Q.δ
    reflects x t _ = cancel {π'Gr 25 (Ω (S₊∙ 19))} 3 2 (inverse 3 2 2 1 refl) x t
      (isoFunInjective (fst (Q.U.adj 25)) _ _
        (homPresℤ· (Q.U.up 25) x (pos 2) ∙ before _ ∙ sym (pres1 (snd (Q.U.adj 25)))))

    square : Divides 3 E²
    square = Map.square 2 (inverse 2 3 1 1 refl) after reflects high (B.J.divides-full 22 1 refl)

abstract
  square : Divides 3 E²
  square u v p = T.rec T.squash₁ (λ { (h , a) → T.rec T.squash₁
    (λ { (s , b) → On.square h a s b u v p }) (Bridge.On.marked h a) }) exists

private module Transfer = Along 3 Lower.comm comm E² square Lower.reduced
open Transfer public using (equivalence; reduce) renaming (target to reduced)

chart : GroupEquiv (C 3) Primary.group
chart = compGroupEquiv Lower.chart equivalence

generator = fst E² Lower.value

marked : fst (fst (fst chart) fone) ≡ generator
marked = cong (fst E²) Lower.marked

twenty-seven-seven : GroupEquiv (C 3) Primary.group
twenty-seven-seven = chart
