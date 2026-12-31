{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NineteenFifthTernary where

-- The two witnesses in π₂₂ J₂(S⁴) show that the incoming cubic
-- boundary on π₂₄(S¹³) retains its order-nine subgroup. Exactness
-- then identifies the ternary part of π₂₄(S⁵) by double suspension.

import Cubical.HITs.PropositionalTruncation as T

private module NineteenRimBoundary where
  -- The two witnesses for the order-nine part of the cubic boundary.
  -- The first is the suspended generator on S³. The second is 24 times
  -- a lift of the ζ-axis of the relative James fibre.

  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Relation.Nullary using (¬_)
  open import StemSeven.TorsionTransfer using (inverse)
  import BoundedThreshold

  private module RimNineAxis where
    -- The second axis in π₂₁ carries the order-nine part of ζ.
    -- Its projection vanishes, and every lift multiplied by 24 has
    -- nonzero boundary of order three.

    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Equiv using (isEquiv; invEq; retEq)
    open import Cubical.Foundations.Pointed
    open import Cubical.Data.Nat using (snotz)
    open import Cubical.HITs.Sn.Base using (S₊∙)
    import Cubical.HITs.SetTruncation as ST
    open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; isInIm; isInKer)
    open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
    open import StemSeven.Cyclic120 using (module Chart)
    open import StemThree.TwoPrimaryReadout using (multiply)
    open import ThreeByThree using (send; Period)
    open import PrimaryHeight using (cancel; powers; Threshold)
    open import MultipleLift using (Divides)
    open import RelativeMultiple using (Killed)
    open import ChosenCharts using (C)
    open import RimProductRealization using (Model)
    open import RimProductAxes using (b)
    open import RimLocalizedHigher using (module A)
    import BoundedKernel
    import TorsionLifts
    open IsGroupHom

    W = π'Gr 20 (S₊∙ 4)
    Eight = (v : S₊∙ 10 →∙ S₊∙ 4) (x : fst A.V) → Period 8 W (fst (π'∘∙Hom 20 v) x)

    module At {F : Pointed₀} (j : Model →∙ F) (p : F →∙ S₊∙ 4)
      (d : Divides 3 (π'∘∙Hom 20 j))
      (bounded : Killed 504 A.G) (e : GroupEquiv (C 504) A.V)
      (step : isEquiv (fst A.E)) (eight : Eight) where
      R = π'Gr 20 F
      h = π'∘∙Hom 20 j
      f = compGroupHom A.β h
      r = π'∘∙Hom 20 p
      module Z = Chart 503 A.V e
      v = pos 56 ℤ[ A.V ]· Z.generator
      w = fst f v

      private
        module M = BoundedKernel.At 3 h d T.∣ 503 , bounded ∣₁

        abstract
          nine : Period 9 A.V v
          nine = sym (multiply A.V Z.generator 9 56) ∙ Z.period _

          triple : Period 3 A.V (pos 3 ℤ[ A.V ]· v)
          triple = sym (multiply A.V v 3 3) ∙ nine

          live : ¬ Period 3 A.V v
          live q = snotz (Z.detect 168 (multiply A.V Z.generator 3 56 ∙ q))

          zero : isInKer r w
          zero = compare v ∙ homPresℤ· g Z.generator (pos 56) ∙ multiply W (fst g Z.generator) 7 8
            ∙ cong (pos 7 ℤ[ W ]·_) (eight (p ∘∙ (j ∘∙ b)) Z.generator) ∙ rUnitℤ· W (pos 7)
            where
            g : GroupHom A.V W
            g = π'∘∙Hom 20 (p ∘∙ (j ∘∙ b))
            compare : (u : fst A.V) → fst r (fst f u) ≡ fst g u
            compare = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
              cong ST.∣_∣₂ (cong (p ∘∙_) (sym (∘∙-assoc j b u)) ∙ sym (∘∙-assoc p (j ∘∙ b) u))

          seen : ¬ Period 3 R w
          seen t = live (sym (retEq E _)
            ∙ cong (invEq E) (sym (A.fourth (pos 3 ℤ[ A.V ]· v)) ∙ cong (fst A.right) kill
              ∙ pres1 (snd A.right) ∙ sym (pres1 (snd A.E))) ∙ retEq E _)
            where
            E : fst A.V Cubical.Foundations.Equiv.≃ fst (π'Gr 21 (S₊∙ 11))
            E = fst A.E , step
            kill : isInKer A.β (pos 3 ℤ[ A.V ]· v)
            kill = M.reflect _ (send {n = 3} A.β _ triple) (homPresℤ· f v (pos 3) ∙ t)

      abstract
        short : Threshold 3 9 R
        short = BoundedThreshold.transfer h 3 9 56 (inverse 3 56 2 37 refl)
          bounded (TorsionLifts.cubic h d)

        hit : {G : Group₀} (δ : GroupHom G R) → ((x : fst R) → isInKer r x → isInIm δ x) →
          T.∥ Σ[ y ∈ fst G ] Period 3 R (fst δ (pos 24 ℤ[ G ]· y)) × (¬ isInKer δ (pos 24 ℤ[ G ]· y)) ∥₁
        hit {G} δ exact = T.map (λ { (y , a) → y ,
          cong (pos 3 ℤ[ R ]·_) (formula y a) ∙ powers R _ 3 8 ∙ cong (pos 8 ℤ[ R ]·_) order
            ∙ rUnitℤ· R (pos 8) ,
          λ h → seen (cancel {R} 3 8 (inverse 3 8 2 5 refl) _ order (sym (formula y a) ∙ h)) })
            (exact w zero)
          where
          order : Period 3 R (pos 3 ℤ[ R ]· w)
          order = sym (multiply R w 3 3) ∙ send {n = 9} f v nine
          formula : (y : fst G) → fst δ y ≡ w → fst δ (pos 24 ℤ[ G ]· y) ≡ pos 8 ℤ[ R ]· (pos 3 ℤ[ R ]· w)
          formula y a = homPresℤ· δ y (pos 24) ∙ cong (pos 24 ℤ[ R ]·_) a ∙ multiply R w 8 3

  open import Cubical.Foundations.Prelude hiding (J)
  open import Cubical.HITs.SetTruncation using (squash₂)
  open import Cubical.Homotopy.Group.Base using (π'Gr)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import Cubical.Algebra.Group.Morphisms using (isInKer)
  open import StemSeven.JamesReading using (module M)
  open import ThreeByThree using (Period)
  open import PrimaryHeight using (Threshold)
  open import RimLocalizedProduct using (Chart; connected; exists; twenty-three)
  open import RimLocalizedHigher using (module Given)
  open import NineteenRimAxes using (module Stage; upper; fourth)
  import EighteenRimEntrance as Earlier
  import EighteenFifthAtThree as Fifth
  import EighteenFiveSixIntegral as Integral
  import EighteenFifthWitness as Witness

  R = π'Gr 20 M.Q.fib
  J = π'Gr 21 M.stage
  δ = M.Q.B→fib 20

  private
    module At (m : Chart) where
      module A = Given connected (fst m) (fst (snd m)) (snd (snd m)) twenty-three
      module Axis = RimNineAxis.At (fst m) Stage.p A.square₂₁ upper
        Witness.Axes.twenty-one-ten Earlier.step Earlier.eight

  abstract
    short : Threshold 3 9 R
    short x t v e = T.rec (squash₂ _ _) (λ m → At.Axis.short m x t v e) exists

    bound : Threshold 3 27 J
    bound = BoundedThreshold.Exact.ternary (M.Q.A→B 21) δ (M.Q.Ker-B→fib⊂Im-A→B 20)
      40 (inverse 3 40 1 13 refl) fourth short

    second : T.∥ Σ[ y ∈ fst J ] Period 3 R (fst δ y) × (¬ isInKer δ y) ×
      isInKer (M.InDegree.realize 21) y ∥₁
    second = T.rec T.squash₁ (λ m → T.map
      (λ { (v , t , h) → pos 24 ℤ[ J ]· v , t , h ,
        homPresℤ· (M.InDegree.realize 21) v (pos 24)
          ∙ Integral.Given.five Fifth.reduced _ })
      (At.Axis.hit m δ (M.Q.Ker-fib→A⊂Im-B→fib 20))) exists

private module TernaryComparisonLine where
  -- Compare a class x in the image of the bottom map with a class
  -- y detected by a ternary boundary. Independence survives any
  -- comparison that lifts multiplication by nine.

  open import Cubical.Foundations.Prelude
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import ChosenCharts using (C)
  open import CubicImageKernel using (thirds)

  private module CyclicNineTest where
    -- A ternary boundary on a cyclic group of order 9m is injective
    -- on three-torsion if its image contains an element of exact order
    -- nine. A second image class can certify this order without choosing
    -- an explicit ninth root.

    open import Cubical.Foundations.Equiv using (invEq)
    open import Cubical.Data.Nat using (ℕ; suc; _·_)
    open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupEquiv; isInIm; isInKer)
    open import StemSeven.TorsionTransfer using (Inverse)
    open import StemSeven.Cyclic120 using (module Chart)
    open import StemThree.TwoPrimaryReadout using (multiply)
    open import PrimaryHeight using (cancel; powers)
    open import ThreeByThree using (send; Period; Reflects)

    module At {X Y : Group₀} (d : GroupHom X Y)
      (n m : ℕ) (size : suc n ≡ m · 9) (inv : Inverse 3 m)
      (e : GroupEquiv (C (suc n)) X)
      (u : fst Y) (period : Period 3 Y u) (live : ¬ (u ≡ GroupStr.1g (snd Y))) where
      private
        module X = GroupStr (snd X)
        module Y = GroupStr (snd Y)
        module Q = Chart n X e
        g = Q.generator
        index : fst X → ℕ
        index x = fst (invEq (fst e) x)

        abstract
          kill : (a : ℕ) → isInKer d (pos a ℤ[ X ]· g) → (y : fst X) → Period a Y (fst d y)
          kill a p y = sym (homPresℤ· d y (pos a)) ∙ cong (fst d)
            (cong (pos a ℤ[ X ]·_) (sym (Q.generates y)) ∙ powers X g a (index y))
            ∙ homPresℤ· d _ (pos (index y)) ∙ cong (pos (index y) ℤ[ Y ]·_) p ∙ rUnitℤ· Y _

          reduce : (a : ℕ) → Period m X (pos (a · 9) ℤ[ X ]· g)
          reduce a = cong (pos m ℤ[ X ]·_) (multiply X g a 9)
            ∙ powers X (pos 9 ℤ[ X ]· g) m a
            ∙ cong (pos a ℤ[ X ]·_) (sym (multiply X g m 9)
              ∙ cong (λ j → pos j ℤ[ X ]· g) (sym size) ∙ Q.period g)
            ∙ rUnitℤ· X _

          nine : (v : fst Y) → pos 3 ℤ[ Y ]· v ≡ u → (k : ℕ) → Period k Y v →
            Σ[ a ∈ ℕ ] k ≡ a · 9
          nine v p k t =
            let j , b = thirds Y u period live k
                  (cong (pos k ℤ[ Y ]·_) (sym p) ∙ powers Y v k 3
                    ∙ cong (pos 3 ℤ[ Y ]·_) t ∙ rUnitℤ· Y (pos 3))
                a , r = thirds Y u period live j
                  (cong (pos j ℤ[ Y ]·_) (sym p) ∙ sym (multiply Y v j 3)
                    ∙ cong (λ l → pos l ℤ[ Y ]· v) (sym b) ∙ t)
            in a , b ∙ cong (_· 3) r ∙ sym (Cubical.Data.Nat.·-assoc a 3 3)

      abstract
        reflect : (y : fst X) → pos 3 ℤ[ Y ]· fst d y ≡ u → Reflects 3 d
        reflect y p x t h =
          let a , r = nine (fst d y) p (index x) (kill _ (cong (fst d) (Q.generates x) ∙ h) y)
          in cancel {X} 3 m inv x t (cong (pos m ℤ[ X ]·_)
            (sym (Q.generates x) ∙ cong (λ l → pos l ℤ[ X ]· g) r) ∙ reduce a)

        from-two : (v : fst Y) → isInIm d u → isInIm d v →
          ((a b : ℕ) → pos a ℤ[ Y ]· v ≡ pos b ℤ[ Y ]· u → Σ[ c ∈ ℕ ] a ≡ c · 3) →
          Reflects 3 d
        from-two v i j independent x t h = T.rec2 (X.is-set _ _)
          (λ { (r , p) (s , q) →
            let a = index r
                b = index s
                c , z = independent a b (cong (pos a ℤ[ Y ]·_) (sym q)
                  ∙ sym (homPresℤ· d s (pos a))
                  ∙ cong (fst d) (cong (pos a ℤ[ X ]·_) (sym (Q.generates s))
                    ∙ powers X g a b ∙ cong (pos b ℤ[ X ]·_) (Q.generates r))
                  ∙ homPresℤ· d r (pos b) ∙ cong (pos b ℤ[ Y ]·_) p)
            in reflect (pos c ℤ[ X ]· g) (sym (homPresℤ· d _ (pos 3))
                 ∙ cong (fst d) (powers X g 3 c ∙ sym (multiply X g c 3)
                   ∙ cong (λ l → pos l ℤ[ X ]· g) (sym z) ∙ Q.generates r) ∙ p)
                 x t h }) i j

  open import Cubical.Data.Nat using (ℕ; _·_)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; isInIm; isInKer)
  import Cubical.Algebra.Group.Properties
  open import ThreeByThree using (Period; Reflects)
  open import StemSeven.TorsionTransfer using (inverse)

  open import PrimaryHeight using (Threshold; powers)
  open import MultipleLift using (Divides)
  import TorsionLifts
  open IsGroupHom

  module At {G B D : Group₀} (j : GroupHom G B) (d : GroupHom G D)
    (lift : Divides 9 j) (bound : Threshold 3 9 D)
    (x y : fst G) (l : isInKer d x) (r : Period 3 D (fst d y))
    (nz : ¬ (isInKer d y)) where
    private
      module G = GroupStr (snd G)
      module B = GroupStr (snd B)
      module D = GroupStr (snd D)

      abstract
        read : (u v : fst G) → fst j u ≡ fst j v → isInKer d v →
          Period 3 D (fst d u) → isInKer d u
        read u v e f t = T.rec (D.is-set _ _) (λ { (z , a) → bound _ t
          (fst d z) (sym (homPresℤ· d z (pos 9)) ∙ cong (fst d) a ∙ pres· (snd d) _ _
            ∙ cong (fst d u D.·_) (presinv (snd d) v ∙ cong D.inv f
              ∙ Cubical.Algebra.Group.Properties.GroupTheory.inv1g D) ∙ D.·IdR _) })
          (TorsionLifts.kernel j 9 lift (u G.· G.inv v)
            (pres· (snd j) _ _ ∙ cong (fst j u B.·_) (presinv (snd j) v ∙ cong B.inv (sym e))
              ∙ B.·InvR _))

    abstract
      independent : (a b : ℕ) → pos a ℤ[ B ]· fst j y ≡ pos b ℤ[ B ]· fst j x →
        Σ[ c ∈ ℕ ] a ≡ c · 3
      independent a b e = thirds D (fst d y) r nz a (sym (homPresℤ· d y (pos a))
        ∙ read (pos a ℤ[ G ]· y) (pos b ℤ[ G ]· x)
          (homPresℤ· j y (pos a) ∙ e ∙ sym (homPresℤ· j x (pos b)))
          (homPresℤ· d x (pos b) ∙ cong (pos b ℤ[ D ]·_) l ∙ rUnitℤ· D (pos b))
          (cong (pos 3 ℤ[ D ]·_) (homPresℤ· d y (pos a)) ∙ powers D (fst d y) 3 a
            ∙ cong (pos a ℤ[ D ]·_) r ∙ rUnitℤ· D (pos a)))

  module Detect {X G B D : Group₀} (f : GroupHom X B) (e : GroupEquiv (C 504) X)
    (j : GroupHom G B) (d : GroupHom G D)
    (square : Divides 3 j) (bound : Threshold 3 9 D)
    (x : fst G) (l : isInKer d x)
    (t : Period 3 B (fst j x)) (nz : ¬ (isInKer j x)) (i : isInIm f (fst j x)) where
    private module A = CyclicNineTest.At f 503 56 refl (inverse 3 56 2 37 refl) e (fst j x) t nz

    abstract
      reflect : (y : fst G) → Period 3 D (fst d y) → ¬ (isInKer d y) →
        isInIm f (fst j y) → Reflects 3 f
      reflect y r h hit = A.from-two (fst j y) i hit
        (At.independent j d (TorsionLifts.nine j square) bound x y l r h)

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation using (squash₂)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using
  (compGroupEquiv; GroupIso→GroupEquiv; invGroupIso)
open import StemSeven.TorsionTransfer using (inverse; module Torsion)
open import ThreeByThree using (send; Period; Reflects)
open import PrimaryHeight using (cancel)
open import ChosenCharts using (C; module All)
open import RelativeMultiple using (Killed)
open import PeriodCharts using (period; along)
open import MultipleLift using (Divides; module By)
open import PrimeTransfer using (module Along)
open import FifthCubicInvariant using (James; Agreement; exists)
open import FifthCubicFibre using (Over)
import FifthCubicBridge as Bridge
import TorsionLifts
import JamesPrimeStep

import StemComplete
import RimProjection
import NineteenRimAxes as Axes
module Rim = NineteenRimBoundary
import NineteenThirdTernary as Lower
import EighteenThirdTernary as Earlier
import EighteenFourthCubic as Four
open IsGroupHom

module A = JamesPrimeStep.At 2 20
E² = A.step
G = π'Gr 23 (S₊∙ 5)
comm = π'-comm 22 {A = S₊∙ 5}
module Primary = Torsion G comm 3

private
  module Old = All RimProjection.complete
  z = Earlier.generator
  x = fst A.low z

  abstract
    three : Period 3 A.D z
    three = snd (fst (fst Earlier.chart) fone)

    lost : isInKer A.E² z
    lost = cancel {π'Gr 22 (S₊∙ 5)} 3 40 (inverse 3 40 1 13 refl)
      _ (send {n = 3} A.E² z three) (Four.forty (fst A.first z))

    first : isInKer Rim.δ x
    first = A.M.Q.Im-A→B⊂Ker-B→fib 20 x T.∣ fst A.first z , refl ∣₁

    high : Divides 3 A.high
    high = By.compose 3 A.next (A.M.Q.A→B 22) Lower.Four.square Axes.bottom

    two : Killed 2 (π'Gr 24 (S₊∙ 13))
    two = along 2 StemComplete.Twelve.thirteen (period 1 1)

module On (h : James) (a : Agreement h) (s : Over h) (b : Bridge.On.Base h a s) where
  module B = Bridge.On.By h a s b
  module Q = A.Over 11 h
  module P = Q.ByMap B.j B.same
  private
    module L = P.Lost z three Earlier.nonzero lost Axes.earlier 27 Rim.bound
      (TorsionLifts.cubic P.bottom (B.J.divides-top 18 0 refl))

    module Proof = TernaryComparisonLine.Detect Q.δ
      (compGroupEquiv (Old.eleven 0) (GroupIso→GroupEquiv (invGroupIso (Q.U.adj 22))))
      P.bottom Rim.δ (B.J.divides-top 18 0 refl) Rim.short x first L.order L.survives L.hit

    abstract
      hit : (y : fst Rim.J) → isInKer A.L.realize y → isInIm Q.δ (fst P.bottom y)
      hit y k = Q.F.Ker-fib→A⊂Im-B→fib 21 _ (B.same 21 y ∙
        isoFunInjective (fst A.L.adj) _ _ (k ∙ sym (pres1 (snd A.L.adj))))

  abstract
    reflects : Reflects 3 Q.δ
    reflects v t e = T.rec (squash₂ _ _) (λ { (y , p , n , k) →
      Proof.reflect y p n (hit y k) v t e }) Rim.second

    square : Divides 3 E²
    square = P.square 2 (inverse 2 3 1 1 refl) two reflects high (B.J.divides-range 19 2 refl)

abstract
  square : Divides 3 E²
  square u v p = T.rec T.squash₁ (λ { (h , a) → T.rec T.squash₁
    (λ { (s , b) → On.square h a s b u v p }) (Bridge.On.marked h a) }) exists

private module Transfer = Along 3 Lower.c comm E² square Lower.reduced
open Transfer public using (equivalence; reduce) renaming (target to reduced)

chart : GroupEquiv (C 3) Primary.group
chart = compGroupEquiv Lower.chart equivalence

generator = fst E² Lower.generator

marked : fst (fst (fst chart) fone) ≡ generator
marked = refl

twenty-four-five : GroupEquiv (C 3) Primary.group
twenty-four-five = chart
