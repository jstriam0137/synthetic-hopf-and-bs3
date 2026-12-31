{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenThirdTernary where

-- The marked 3-primary generator on S⁵ in diagonal fifteen
-- maps to the generator in π₂₁(S³) by α₁(3) after suspension.

open import Cubical.Foundations.Prelude
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Algebra.Group.Morphisms
open import ThreeByThree using (send; Period; Reflects)
open import RelativeMultiple using (Killed)
open import ThirdCubicProductMap using (module Degree; R)
open import PrimitiveDegree using (Primitive)

private module ThirdCubicNextProjection where
  -- The image of π₂₂(S⁷) in the cubic James fibre has exponent
  -- dividing 40. Indeed the ternary subgroup suspends twice and the
  -- boundary of its generator factors through the degree-three map.
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.HLevels using (isPropΠ)
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Homotopy.Loopspace using (Ω)
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; π'-comm; 1π')
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupIso→GroupEquiv)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import StemSeven.TorsionTransfer using (inverse)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import MultipleLift using (Divides; module By)
  open import ThirdCubicInvariant using (James)
  open import ThirdCubicBridge using (Bridge; Extended; Higher)
  open import ThirdCubicLifting using (module L; module A; module B)
  open import ThirdCubicBottom using (d)
  open import HigherStems.ScalarComposition using (target-degree)
  open import HigherStems.SuspendedDegree using (suspended-degree-class)
  open import HopfLiftDesuspension using (suspend-composite-at)
  import DoubleSuspensionBoundary
  import CoprimeComparison
  import TorsionLifts
  open IsGroupHom

  W = π'Gr 19 (S₊∙ 5)
  Z = π'Gr 21 (S₊∙ 7)
  Y = π'Gr 20 (S₊∙ 7)
  E₅ = suspMapπ'Hom {A = S₊∙ 5} 19
  E² = compGroupHom E₅ (suspMapπ'Hom {A = S₊∙ 6} 20)
  post = π'∘∙Hom 19 d

  module Given (reflect : Reflects 3 E₅) (lift : Divides 3 E²)
      (period : Killed 120 Z) where
    private
      abstract
        after : (w : fst W) → fst E₅ (fst post w) ≡ pos 3 ℤ[ π'Gr 20 (S₊∙ 6) ]· fst E₅ w
        after = S.elim (λ _ → S.isSetPathImplicit) λ g →
          cong S.∣_∣₂ (suspend-composite-at 4 19 d g)
            ∙ cong (S.map (_∘∙ suspMap 19 g)) (suspended-degree-class 4 3)
            ∙ target-degree g 3

        erase : (w : fst W) → Period 3 W w → isInKer post w
        erase w t = reflect _ (send {n = 3} post w t) (after w ∙ send {n = 3} E₅ w t)

    module At (h : James) (e : Higher h)
      (kill : (x : fst (Degree.G 16)) → Period 64 Y (fst (L.H h 19) x))
      (α : fst R) (three : Period 3 R α) (prim : Primitive R α) where
      s = Extended.basic (Higher.extended e)
      open Bridge s
      private
        module J = DoubleSuspensionBoundary.On {X = S₊∙ 7} h using (exact; δ)
        i = F.fib→A 19
        δ = J.δ 19
        D = π'Gr 19 F.fib
        G = π'Gr 19 (Ω (S₊∙ 3))
        f = compGroupHom (π'∘∙Hom 4 k) (F.fib→A 4)
        module C = CoprimeComparison.Along 3 (π'-comm 18 {A = F.fib}) i
          using (kernel; saturated; square)
        module Bottom (u : S₊∙ 5 →∙ X) (p : fst f S.∣ u ∣₂ ≡ α) where
          module M = ThirdCubicBottom.At.Mark h s u
            (subst (Period 3 R) (sym p) three) (subst (Primitive R) (sym p) prim) using (module Along)
          abstract
            annihilate : (x : fst W) → Period 3 W x → isInKer δ (fst E² x)
            annihilate = S.elim (λ _ → isProp→isSet (isPropΠ λ _ → S.squash₂ _ _))
              λ v a → M.Along.vanish 19 v (send {n = 3} E² S.∣ v ∣₂ a) (erase S.∣ v ∣₂ a)

        abstract
          vanish : (x : fst Z) → Period 3 Z x → isInKer δ x
          vanish x p = T.rec (S.squash₂ _ _) (λ { (v , t) → from v t }) (onto α)
            where
            from : (v : π' 5 X) → fst f v ≡ α → isInKer δ x
            from = S.elim (λ _ → isProp→isSet (isPropΠ λ _ → S.squash₂ _ _)) λ u q →
              T.rec (S.squash₂ _ _) (λ { (w , t , r) → cong (fst δ) (sym r)
                ∙ Bottom.annihilate u q w t }) (TorsionLifts.lift E² 3 lift x p)

          bound : (x : fst D) → isInKer i x → Period 40 D x
          bound x p = T.rec (S.squash₂ _ _) (λ { (v , t) →
            cong (pos 40 ℤ[ D ]·_) (sym t) ∙ sym (homPresℤ· δ v (pos 40))
            ∙ vanish _ (sym (multiply Z v 3 40) ∙ period v) }) (J.exact 19 x p)

          cover : (y : fst G) → isInIm i (pos 64 ℤ[ G ]· y)
          cover y = F.Ker-A→B⊂Im-fib→A 19 _ (homPresℤ· (F.A→B 19) y (pos 64)
            ∙ sym (Iso.ret (fst (B.adj 19)) _)
            ∙ cong (fst (B.down 19)) (homPresℤ· (B.up 19) (fst (F.A→B 19) y) (pos 64)
              ∙ cong (λ z → pos 64 ℤ[ Y ]· fst (B.up 19) (fst (F.A→B 19) z))
                (sym (Iso.ret (fst (A.adj 19)) y)) ∙ kill (fst (A.up 19) y))
            ∙ pres1 (snd (B.down 19)))

      abstract
        square : Divides 3 (Degree.projection 16 h)
        square = By.compose 3 i (A.up 19)
          (C.square (C.kernel 40 (inverse 40 3 27 2 refl) bound) (C.saturated 64 1 21 refl cover))
          (By.equivalence 3 (GroupIso→GroupEquiv (A.adj 19)))

open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Nat using (snotz)
open import Cubical.Data.Fin using (fzero; fone)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import StemSeven.TorsionTransfer using (module Torsion)
open import ChosenCharts using (C; K; _⊕_)
open import PeriodCharts using (period; along; both; times)
open import MultipleLift using (Divides)
open import PrimeTransfer using (module Along; Reduced)
open import ThirdCubicInvariant using (James; Agreement; exists)
open import ThirdCubicBridge using (Higher; through-nineteen)
open import ThirdCubicImage using (charts)
open ThirdCubicNextProjection using (Z; W; E₅; E²; module Given)
open import FifteenThroughSeven using (G₇)
open import FifteenMiddle using (twenty-two-seven)
open import SixteenLowCharts using (twenty-one-five)
import ThirdCubicTwentieth
import ThirdCubicDescent
import FifteenCubicMark as Mark
import FifteenFifth as Five
import FifteenSeventh as Seven
open IsGroupHom

open Degree 16 using (G; read)
comm = π'-comm 19 {A = S₊∙ 3}
module Primary = Torsion G comm 3
module Basis = ThirdCubicDescent.Given charts using (indivisible; three; α)
map = read Basis.α
generator = fst map (fst (fst (fst Mark.five) fone))

abstract
  fifth-period : Killed 2 (π'Gr 20 (S₊∙ 5))
  fifth-period = along 2 twenty-one-five (both {C 2} {C 2} 2 (period 1 1) (period 1 1))

private
  module A = Along 3 Five.comm Seven.comm E² Seven.square Five.reduced
  E₆ = suspMapπ'Hom {A = S₊∙ 6} 20
  abstract
    seven : Killed 120 Z
    seven x = T.rec (S.squash₂ _ _) (λ e → along 120 e model x) twenty-two-seven
      where
      model : Killed 120 G₇
      model = both {K} {(C 8 ⊕ C 2) ⊕ (C 3 ⊕ C 5)} 120
        (both {C 2} {C 2} 120 (period 1 60) (period 1 60))
        (both {C 8 ⊕ C 2} {C 3 ⊕ C 5} 120
          (both {C 8} {C 2} 120 (period 7 15) (period 1 60))
          (both {C 3} {C 5} 120 (period 2 40) (period 4 24)))

    small : Killed 6 (π'Gr 20 (S₊∙ 5))
    small = times {π'Gr 20 (S₊∙ 5)} 3 2 fifth-period

    reflect : Reflects 3 E₅
    reflect x p t = A.reflect x p (cong (fst E₆) t ∙ pres1 (snd E₆))

  module Projection = Given reflect Seven.square seven using (module At)

abstract
  seven-period : Killed 120 Z
  seven-period = seven

  -- This projection is also the preceding map for the degree-21
  -- comparison of the normalized third James invariant.
  projection : (h : James) → Agreement h → Divides 3 (Degree.projection 16 h)
  projection h a x y t = T.rec T.squash₁ (λ e →
    Projection.At.square h e (ThirdCubicTwentieth.Given.kills h a)
      Basis.α Basis.three Basis.indivisible x y t) (through-nineteen h a)

  square-for : (x : fst R) → Primitive R x → Divides 3 (read x)
  square-for x prim y z p = T.rec T.squash₁ (λ { (h , a) → T.rec T.squash₁ (λ e →
    Degree.At.square 16 h e (projection h a) small (Higher.to-fibre₂₀ e) x prim y z p)
      (through-nineteen h a) }) exists

private
  square : Divides 3 map
  square = square-for Basis.α Basis.indivisible

  module Result = Along 3 Five.comm comm map square Five.reduced using (equivalence; target)

reduced : Reduced 3 G
reduced = Result.target

chart : GroupEquiv (C 3) Primary.group
chart = compGroupEquiv Mark.five Result.equivalence

marked : fst (fst (fst chart) fone) ≡ generator
marked = refl

abstract
  nonzero : ¬ (generator ≡ 1π' 21)
  nonzero t = snotz (cong fst (sym (retEq (fst chart) fone)
    ∙ cong (invEq (fst chart)) (kerGroup≡ Primary.scale (marked ∙ t)
      ∙ sym (pres1 (snd chart))) ∙ retEq (fst chart) fzero))
