{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NineteenRimAxes where

-- The projected rim has quaternionic degree ±2, so the first
-- axis detects ternary torsion. The other axis dies after doubling,
-- by the product formula for the marked thirteenth stem.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import RelativeMultiple using (Killed)

private module RimPrimaryAction where
  -- The projected right axis is some map S¹⁰ → S⁴. Its composite
  -- with the raised α₁ is zero because π₁₃(S⁴) has exponent two.
  -- The β₁ input to the product is arbitrary here.

  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
  open import ThreeByThree using (send; Period)
  open import RimLocalizedHigher using (module D)
  open import RimProductAxes using (b)
  import RimProductRealization
  open ST using (∣_∣₂)
  open IsGroupHom

  X = π'Gr 12 (S₊∙ 4)
  H = π'Gr 22 (S₊∙ 4)
  module V = GroupStr (snd D.V)

  module With (a : S₊∙ 13 →∙ S₊∙ 10) (t : Period 3 (π'Gr 12 (S₊∙ 10)) ∣ a ∣₂)
    (small : Killed 2 X) where
    product : π' 23 (S₊∙ 13) → fst D.V
    product x = V.inv (fst (π'∘∙Hom 22 a) x)

    private
      module A = GroupStr (snd X)

      abstract
        dies : (q : S₊∙ 10 →∙ S₊∙ 4) → ∣ q ∘∙ a ∣₂ ≡ 1π' 13
        dies q = sym (A.·IdR _) ∙ cong (∣ q ∘∙ a ∣₂ A.·_) (sym (small ∣ q ∘∙ a ∣₂))
          ∙ send {n = 3} (π'∘∙Hom 12 q) ∣ a ∣₂ t

        then : (q : S₊∙ 10 →∙ S₊∙ 4) → (v : π' 23 (S₊∙ 13)) →
          isInKer (π'∘∙Hom 22 q) (fst (π'∘∙Hom 22 a) v)
        then q = ST.elim (λ _ → ST.isSetPathImplicit) λ v →
          cong ∣_∣₂ (sym (∘∙-assoc q a v))
          ∙ cong (ST.map (_∘∙ v)) (dies q)
          ∙ cong ∣_∣₂ (constantPointed≡ (const∙ _ _ ∘∙ v) refl)

    abstract
      vanishes : (q : S₊∙ 10 →∙ S₊∙ 4) → (x : π' 23 (S₊∙ 13)) → isInKer (π'∘∙Hom 22 q) (product x)
      vanishes q x = presinv (snd (π'∘∙Hom 22 q)) _ ∙ cong (GroupStr.inv (snd H))
        (then q x)
        ∙ GroupTheory.inv1g H

      action : {F : Pointed₀} (j : RimProductRealization.Model →∙ F) (p : F →∙ S₊∙ 4)
        (x : π' 23 (S₊∙ 13)) → fst (π'∘∙Hom 22 p) (fst (π'∘∙Hom 22 j)
          (fst D.β (product x))) ≡ 1π' 23
      action j p x = agree (product x) ∙ vanishes (p ∘∙ (j ∘∙ b)) x
        where
        agree : (v : fst D.V) → fst (π'∘∙Hom 22 p) (fst (π'∘∙Hom 22 j)
          (fst D.β v)) ≡ fst (π'∘∙Hom 22 (p ∘∙ (j ∘∙ b))) v
        agree = ST.elim (λ _ → ST.isSetPathImplicit) λ v →
          cong ∣_∣₂ (cong (p ∘∙_) (sym (∘∙-assoc j b v)) ∙ sym (∘∙-assoc p (j ∘∙ b) v))

private module RimProjectionNineteen where
  -- Combine both comparisons for the relative James fibre. Suspension
  -- of ternary classes from S³ survives the stage in degree 22, while
  -- in degree 23 the bottom inclusion has all multiplication lifts.

  open import Cubical.Data.Unit using (tt)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.Connected
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; π'-comm; 1π')
  open import Cubical.Homotopy.Group.LES using (module π'LES)
  open import Cubical.Algebra.Group.Morphisms using
    (GroupHom; GroupEquiv; IsGroupHom; isInIm; isInKer)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import StemSeven.TorsionTransfer using (inverse)
  open import MultipleLift using (Divides)
  open import ThreeByThree using (send; Period; Reflects)
  open import TernaryCohomology using (Quiet)
  open import RimProductRealization using (Model; Comparison)
  open import RimLocalizedHigher using (module A; module B; module D; module Given)
  open import RimPrimaryAxis using (X; Y; E; Detect)
  import RimPrimaryAxis as Axis
  import RimPrimaryProduct as Product
  import FibreLiftingSquare as Square
  open IsGroupHom

  module At {J : Pointed₀} (i : S₊∙ 4 →∙ J) where
    module Q = π'LES i
    F = Q.fib
    p : F →∙ S₊∙ 4
    p = fst , refl
    entry = compGroupHom E (Q.A→B 21)

    module With (c : isConnected 8 (typ F)) (j : Model →∙ F) (cj : isConnectedFun 4 (fst j))
      (test : Comparison j) (gap : Quiet (typ F) 23)
      (r : GroupHom B.U X) (d : Detect r)
      (agree : (u : fst B.U) → fst (Q.fib→A 21) (fst (π'∘∙Hom 21 j) (fst B.α u)) ≡ fst r u)
      (two : Killed 2 Y) where
      module S = Given c j cj test gap
      module L = Axis.At {F} (S.Q.A→B 21) (Q.fib→A 21) r S.square₂₂ d agree two
        using (module With; reflect)
      private
        g = Q.fib→A 22
        module P = Square.Through 3 (π'-comm 21 {A = S₊∙ 4}) (S.Q.A→B 22) g using (projected)
        module H = Square.At 3 21 i using (from-image)

      abstract
        earlier : Killed 504 A.G → Killed 120 B.U → Killed 120 X → Reflects 3 E → Reflects 3 entry
        earlier first seven four mono x a t = mono x a
          (L.With.separate seven four (S.covers₂₂ 503 first) _ (send {n = 3} E x a)
            T.∣ x , refl ∣₁ (Q.Ker-A→B⊂Im-fib→A 21 _ t))

        bottom : Killed 120 B.G → Killed 2 D.U →
          (e : GroupEquiv Product.P Product.Y) → (z : fst D.V) →
          fst (fst e) (((0 , tt) , (1 , tt)) ,
            (0 , tt)) ≡ fst D.E z →
          isInKer (compGroupHom (S.Q.A→B 22) g) (fst D.β z) →
          Divides 3 (Q.A→B 22)
        bottom bound small e z a t = H.from-image
          (P.projected (S.covers₂₃ 119 bound) 2 (inverse 2 3 1 1 refl)
            (Product.At.projected small e z a (compGroupHom (S.Q.A→B 22) g) t))
          L.reflect

open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import ChosenCharts using (C; K; _⊕_; module All)
open import StemSeven.JamesReading using (module M)
open import StemSeven.TripledStem using (q; chart)
open import UnstableClient using (quaternionic)
open import PeriodCharts using (period; along; both; times)
open import MultipleLift using (Divides)
open import ThreeByThree using (send; Period; Reflects)
open import SuspendedClasses using (pointed)
open import SuspensionComposition using (iterate; module Post; raise)
open import RimLocalizedHigher using (module A; module B; module D; bound₂₁; bound₂₂)
open import RimPrimaryAxis using (X; Y; E; detect; Detect)
open import RimLocalizedProduct using (Marked; marked; connected; twenty-three)
open import EighteenThirdTernary using (seven-period)
open import FourteenSelected using (twenty-one-seven)
import StemSeven.JamesCoordinates as Coordinates
import RimProjection
import RimProjectionDegree as Degree
private module N = RimProjectionNineteen using (module At)
module Action = RimPrimaryAction using (module V; module With; X)
import EighteenThirdIntegral as Third
import FifteenSeventh as Fifteen
import SixteenFromFive as Sixteen
import BetaOne as Alpha
import AlphaBetaFive as AB
import ThirteenOddSpheres as Odd
import ThirteenUpperCharts as Charts
import StemComplete
open IsGroupHom

module Stage = N.At M.bottom
private
  module R = Degree.On 20 using (post; suspended)
  module C₀ = All RimProjection.complete using (thirteen-four; twenty-two-eleven)
  module L = Coordinates.On q chart 20
  module Twelve = StemComplete.Twelve using (eleven)
  F = Stage.F

  abstract
    mono : Reflects 3 E
    mono x _ t = L.injective x (cong (fst L.∂) t ∙ pres1 (snd L.∂))

    detects : Detect R.post
    detects = detect R.post R.suspended Fifteen.square

    small : Killed 2 Y
    small = along 2 Twelve.eleven (period 1 1)

    four : Killed 120 X
    four = along 120 (quaternionic 20)
      (both {B.U} {π'Gr 20 (S₊∙ 3)} 120 seven-period
        (times {π'Gr 20 (S₊∙ 3)} 10 12 Third.exponent))

    pair : Killed 504 A.G
    pair = bound₂₁ 504 (along 504 twenty-one-seven
      (both {C 8 ⊕ C 4} {C 3} 504 (both {C 8} {C 4} 504 (period 7 63) (period 3 126))
        (period 2 168))) (along 504 C₀.twenty-two-eleven (period 503 1))

    next : Killed 120 B.G
    next = bound₂₂ 120 seven-period (times {Y} 60 2 small)

    ninth : Killed 2 Action.X
    ninth = along 2 C₀.thirteen-four (both {C 2} {K} 2 (period 1 1)
      (both {C 2} {C 2} 2 (period 1 1) (period 1 1)))

  α = raise 7 4 5 (Alpha.α₁ 0)
  β = fst (iterate 17 7 5) AB.β₈
  module U = Action.With α (send {n = 3} (iterate 7 4 5) ST.∣ Alpha.α₁ 0 ∣₂ (Alpha.three 0)) ninth
    using (action; product)
  z = U.product β

  abstract
    marked-product : fst (fst Charts.OnEleven.chart)
      (((0 , tt) , (1 , tt)) , (0 , tt)) ≡ fst D.E z
    marked-product = Charts.OnEleven.odd ∙ sym (presinv (snd D.E) _)
      ∙ cong (fst D.E) (cong Action.V.inv (Post.natural 17 7 4 (Alpha.α₁ 0) 5 AB.β₈))

  module Given (m : Marked) where
    j = fst (fst m)
    abstract
      agrees : (u : fst B.U) →
        fst (M.Q.fib→A 21) (fst (π'∘∙Hom 21 j) (fst B.α u)) ≡ fst R.post u
      agrees = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
        pointed (isConnectedSubtr 3 2 (sphereConnected 4)) _ _
          (funExt λ x → cong fst (snd m (fst u x)))

    module Result = Stage.With connected j (fst (snd (fst m))) (snd (snd (fst m)))
      twenty-three R.post detects agrees small using (bottom; earlier)

    abstract
      first : Reflects 3 Stage.entry
      first = Result.earlier pair seven-period four mono

      second : Divides 3 (M.Q.A→B 22)
      second = Result.bottom next Sixteen.exponent Charts.OnEleven.chart z marked-product
        (U.action j Stage.p β)

abstract
  earlier : Reflects 3 Stage.entry
  earlier x a t = T.rec (ST.squash₂ _ _) (λ m → Given.first m x a t) marked

  bottom : Divides 3 (M.Q.A→B 22)
  bottom x y e = T.rec T.squash₁ (λ m → Given.second m x y e) marked

  upper : Killed 504 A.G
  upper = pair

  fourth : Killed 120 X
  fourth = four
