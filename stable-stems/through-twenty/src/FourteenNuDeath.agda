{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenNuDeath where

-- The binary composite νd is simultaneously killed by two and
-- by three. Interchange is needed here, since the finite Adams
-- calculation sees the product in the opposite order.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.HITs.SetTruncation as ST

private module FourteenProductPeriod where
  -- Apply the finite Adams theorem at S³². A test by multiplication
  -- by three can be transported from the first stable sphere.

  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)

  private module AdamsProductBound where
    -- An integral consequence of the finite Adams calculation. If
    -- π₄₅ S³² has no 2-torsion then every product through S⁴³ lies
    -- in 4π₄₆ S³², as tested by all homomorphisms killing fourth multiples.

    open import Cubical.Data.Unit using (tt)
    open import Cubical.Algebra.Group.Morphisms using (GroupHom)
    open import BinaryTowerLES using (V; module Op)
    open import AdamsProfiles
    import AdamsTimeline as Timeline

    private module AdamsSixthAxis where
      -- Only three observations can see stem fourteen from filtration
      -- four onwards. Their Sq¹ entries survive restriction to the Moore
      -- space. This realizes the last observation on a fourfold multiple.
      open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
      open import Cubical.Data.Nat using (suc; zero)
      open import Cubical.Data.List using ([]; _∷_)
      open import Cubical.Data.Fin.Base using (Fin)
      open import Cubical.Foundations.HLevels using (isPropΠ)
      open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
      open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
      open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
      open import HopfInvariantOne.Geometry.FiniteEMTower using (evaluation)
      import HopfInvariantOne.Geometry.SphereFundamentalCross as Sphere
      open import TowerImage using (Zero; Four; module Through; terminal)
      import TowerDoubleLift as Track
      import TwoCellOperations as Cell
      import FirstSquare as One
      open import SteenrodChains using (Key; _#_; Chain)
      open import FreeSteenrodLayer using (module Layer)
      open import AdamsEight
      open import AdamsDoubleReadout using (module At; module Component)
      open import AdamsDivision using (degree46)

      private
        module A = At 44 using (S; Hit; Reads; twice)
        module H = Track.At 44 using (Step; module Move; module Twice)
        module E = Layer P4 27 using (fundamental; L; Idx; coordinates; reads; factors)
        module F = Layer P5 26 using (fundamental; L)
        module U = Sphere.Top 46 using (gen; nonzero)
        i : Fin 8
        i = 3 , tt
        j : Fin 7
        j = 3 , tt
        k : Fin 6
        k = 3 , tt
        l : Key
        l = 3 # (1 ∷ [])
        tail : Chain → Chain
        tail [] = []
        tail (_ ∷ z) = z

        axis : (t : E.Idx) → A.S →∙ E.factors t
        axis (zero , _) = const∙ _ _
        axis (1 , _) = const∙ _ _
        axis (2 , _) = const∙ _ _
        axis (3 , _) = U.gen
        axis (suc (suc (suc (suc m))) , h) = const∙ _ _

        arrow : A.S →∙ E.L
        arrow = evaluation {L = E.coordinates} axis

        abstract
          detects : A.Hit E.L (E.fundamental 3)
          detects = T.∣ arrow , (λ e → U.nonzero
            (sym (cong (coHomFun∙ 46 arrow) (E.reads i)
              ∙ cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM 46) refl)) ∙ e)) ∣₁

      module AtTower (t : T₈) where
        open Timeline.Over t
        a = ST.∣ o₄ i ∣₂
        b = ST.∣ o₅ j ∣₂
        c = ST.∣ o₆ k ∣₂

        private
          module A₄ = H.Move P4 27 X₄ o₄ (E.fundamental 3) a
            (Component.reads P4 27 X₄ o₄ i) using (hit; module Next)
          module A₅ = H.Move P5 26 X₅ o₅ (F.fundamental 3) b
            (Component.reads P5 26 X₅ o₅ j) using (module Next)
          module R₅ = Step₅.M.B (x₄ t₄) using (incidence; boundary)
          module R₆ = Step₆.M.B (x₅ t₅) using (incidence; boundary)

        abstract
          start : Op.Odd (V 44 X₀) → A.Hit X₄ a
          start h = A₄.hit (From.realizes h) detects

          first : H.Step {X₄} {X₅} (B₄.proj 45) a b
          first = A₄.Next.step b (R₅.boundary j) (R₅.incidence (snd t₅) j) λ z →
            Cell.AtLayer.Along.leading P4 26 19 A.twice z l (tail (R5 3)) tt
                ∙ One.natural z 46 (E.fundamental 3)

          second : H.Step {X₅} {X₆} (B₅.proj 45) b c
          second = A₅.Next.step c (R₆.boundary k) (R₆.incidence (snd t₆) k) λ z →
            Cell.AtLayer.Along.leading P5 25 20 A.twice z l (tail (R6 3)) tt
                ∙ One.natural z 46 (F.fundamental 3)

        -- This applies to every test annihilating fourth multiples. In
        -- particular, no choice of representatives is needed in its target.
        module Image {G : Group₀} (f : GroupHom (V 45 X₄) G) where
          private
            module P₄ = Through (B₄.proj 45) f using (g; inherit)
            module P₅ = Through (B₅.proj 45) P₄.g using (g; inherit)
            module P₆ = Through (B₆.proj 45) P₅.g using (g; inherit)
            module P₇ = Through (B₇.proj 45) P₆.g using (descend; g; inherit)
            module Pair = H.Twice {X₄} {X₅} {X₆} (B₄.proj 45) (B₅.proj 45)
              a b c first second using (marked)

          abstract
            vanishing : Op.Odd (V 44 X₀) → Four f → Zero P₅.g
            vanishing odd h = T.rec (isPropΠ λ _ → GroupStr.is-set (snd G) _ _)
              (λ v → C₆.Axis.descend k P₅.g tt end ST.∣ fst v ∣₂ (snd (snd v)) (fst (snd v)))
              (Pair.marked f h (start odd))
              where
              end : Zero P₆.g
              end = P₇.descend (C₇.all 45 tt) (terminal P₇.g
                (P₇.inherit (P₆.inherit (P₅.inherit (P₄.inherit h)))) (degree46 t))

    open import Cubical.Data.Nat.Order using (<→≢)
    open import Cubical.HITs.Sn.Base using (S₊∙)
    open import TowerImage using (Four; module Through)
    import TowerPrecomposition as Compose
    open import AdamsEight using (T₈; exists₈)

    module Test {G : Group₀} (f : GroupHom (V 45 (S₊∙ 32)) G)
      (h : Four f) (odd : Op.Odd (V 44 (S₊∙ 32))) (μ : S₊∙ 46 →∙ S₊∙ 43) where
      module A = Compose.At 42 45 μ using (Kills; pre; module Layer)

      private module Witness (t : T₈) where
        open Timeline.Over t
        module P₀ = Through (B₀.proj 45) f using (g; inherit)
        module L₀ = A.Layer P0 31 X₀ o₀ using (previous; last)
        module P₁ = Through (B₁.proj 45) P₀.g using (g; inherit)
        module L₁ = A.Layer P1 30 X₁ o₁ using (previous; last)
        module P₂ = Through (B₂.proj 45) P₁.g using (g; inherit)
        module L₂ = A.Layer P2 29 X₂ o₂ using (previous; last)
        module P₃ = Through (B₃.proj 45) P₂.g using (g; inherit)
        module L₃ = A.Layer P3 28 X₃ o₃ using (previous; last)
        module P₄ = Through (B₄.proj 45) P₃.g using (g; inherit)
        module L₄ = A.Layer P4 27 X₄ o₄ using (previous; last)
        module P₅ = Through (B₅.proj 45) P₄.g using (g; inherit)
        module L₅ = A.Layer P5 26 X₅ o₅ using (previous; last)

        abstract
          conclusion : A.Kills {X₀} f
          conclusion = L₀.previous f (C₀.all 42 tt)
            (L₁.previous P₀.g (C₁.all 42 tt)
            (L₂.previous P₁.g (C₂.all 42 tt)
            (L₃.previous P₂.g (C₃.all 42 tt)
            (L₄.previous P₃.g (C₄.all 42 tt)
            (L₅.last P₄.g (<→≢ (2 , refl))
              (AdamsSixthAxis.AtTower.Image.vanishing t P₃.g odd
                (P₃.inherit (P₂.inherit (P₁.inherit (P₀.inherit h))))))))))

      abstract
        vanishes : A.Kills {S₊∙ 32} f
        vanishes x = T.rec (GroupStr.is-set (snd G) _ _) (λ t → Witness.conclusion t x) exists₈

  open import Cubical.Foundations.Equiv using (retEq)
  open import Cubical.Data.Nat using (suc; zero)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.Homotopy.Group.Base
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; invGroupEquiv; GroupEquiv→GroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
  open import StableStems.Range using (module Stem)
  open import StemSeven.Cyclic120 using (module Chart)
  open import SuspensionComposition using (S; raise; iterate; module Post)
  open import ReadSuspensions using (on-map)
  open import StemSeven.TorsionTransfer using (module Torsion)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import ThreeByThree using (Period)
  open import DyadicPowers using (module Op)
  open import TowerImage using (Four)
  open import FourteenthDescent using (Stable)
  import FifthRimPeriod as Rim
  import ThirteenComplete as Previous

  open IsGroupHom

  private
    module Arithmetic (G : Group₀) where
      private module U = GroupStr (snd G)
      double : (x : fst G) → Op.twice G x ≡ pos 2 ℤ[ G ]· x
      double x = cong (x U.·_) (sym (U.·IdR x))

      abstract
        odd : ((x : fst G) → Period 3 G x) → Op.Odd G
        odd p x e = sym (U.·IdR x)
          ∙ cong (x U.·_) (sym (sym (double x) ∙ e)) ∙ p x

        fourth : ((x : fst G) → Period 12 G x) → (x : fst G) →
          Period 3 G (Op.twice G (Op.twice G x))
        fourth p x = cong (pos 3 ℤ[ G ]·_) (double (Op.twice G x)
          ∙ cong (pos 2 ℤ[ G ]·_) (double x) ∙ sym (multiply G x 2 2))
          ∙ sym (multiply G x 3 4) ∙ p x

    A = Stem.G 13 17
    B = Stem.G 14 16
    module C = Chart 2 A (Previous.stable 17) using (period)
    up = Stem.stabilize 14 16
    down = GroupEquiv→GroupHom (invGroupEquiv up)
    triple = Torsion.scale Stable (π'-comm 28 {A = S₊∙ 16}) 3
    test = compGroupHom down triple

    abstract
      odd : Op.Odd A
      odd = Arithmetic.odd A C.period

      admissible : Four test
      admissible x = cong (fst triple)
        (pres· (snd down) (Op.twice B x) (Op.twice B x)
          ∙ cong (Op.twice Stable) (pres· (snd down) x x))
        ∙ Arithmetic.fourth Stable Rim.period (fst down x)

      evaluate : (x : fst Stable) → fst test (fst (iterate 29 15 16) x) ≡ pos 3 ℤ[ Stable ]· x
      evaluate x = cong (fst triple) (retEq (fst up) x)

  abstract
    composite : (g : S₊∙ 27 →∙ S₊∙ 16) (u : S₊∙ 30 →∙ S₊∙ 27) →
      Period 3 Stable ST.∣ g ∘∙ u ∣₂
    composite g u = sym (evaluate ST.∣ g ∘∙ u ∣₂)
      ∙ cong (fst test) (Post.natural 29 26 15 g 16 ST.∣ u ∣₂
        ∙ cong (fst (π'∘∙Hom 45 (raise 26 15 16 g))) (on-map 29 26 16 u))
      ∙ AdamsProductBound.Test.vanishes test admissible odd (raise 29 26 16 u) ST.∣ raise 26 15 16 g ∣₂

open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import StableStems.Range using (module Stem)
open import SpectrumCharts using (G; class; from-base)
open import ThreeByThree using (Period)
open import SectionMarkings using (on-pairs)
open import SuspensionComposition using (raise)
open import ReadSuspensions using (on-class)
open import FourteenSpectrumSigns using (module NuRight; nu-sign)
open import FourteenSpectrumNu using (hopf; d; binary; nu-d; two; module Out)
open import FourteenQuaternionicAxis using (νd)
open FourteenProductPeriod using (composite)
open import FourteenthDescent using (Stable)
import FifthRimPeriod as Rim
open IsGroupHom

private
  module A = GroupStr (snd (G 14 0))
  module Group (V : Group₀) where
    private module U = GroupStr (snd V)
    abstract
      cancel : (x : fst V) → Period 2 V x → Period 3 V (U.inv x) → x ≡ U.1g
      cancel x twice thrice = sym (U.·IdR x) ∙ cong (x U.·_) (sym twice)
        ∙ cong (pos 3 ℤ[ V ]·_) (GroupTheory.invUniqueR V
          (cong (x U.·_) (sym (U.·IdR x)) ∙ twice)) ∙ thrice

  abstract
    on-maps : (f : Stem.Representative 11 0) (g : Stem.Representative 3 0) →
      Period 3 (G 14 0) (NuRight.product (class 11 3 f) (class 3 11 g))
    on-maps f g = subst (Period 3 (G 14 0))
      (sym (NuRight.evaluate (class 11 3 f) (class 3 11 g) (raise 23 12 3 f) (raise 7 4 21 g)
        (on-class 23 12 3 (from-base 11 3) f) (on-class 7 4 21 (from-base 3 11) g)))
      (Out.period {3} ST.∣ raise 23 12 3 f ∘∙ raise 7 4 22 g ∣₂
        (composite (raise 23 12 3 f) (raise 7 4 22 g)))

abstract
  right : (x : fst (G 11 3)) (y : fst (G 3 11)) → Period 3 (G 14 0) (NuRight.product x y)
  right = on-pairs 11 3 3 11 (λ x y → Period 3 (G 14 0) (NuRight.product x y))
    (λ _ _ → A.is-set _ _) on-maps

  in-spectrum : binary ≡ A.1g
  in-spectrum = Group.cancel (G 14 0) binary two
    (subst (Period 3 (G 14 0)) (nu-sign hopf d ∙ cong A.inv nu-d) (right d hopf))

  vanishes : νd ≡ 1π' 30
  vanishes = sym (Out.base νd) ∙ cong Out.down in-spectrum ∙ pres1 (snd Out.to-base)

  exponent : (x : fst Stable) → Period 6 Stable x
  exponent = Rim.if-binary-zero vanishes
