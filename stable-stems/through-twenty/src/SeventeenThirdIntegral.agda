{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenThirdIntegral where

-- A finite exponent and the two primary readouts suffice.
-- The Hopf fibration and the quaternionic splitting transport
-- the computation to S² and S⁴.

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import ThreeByThree using (Period)

private module SeventeenThirdFinite where
  -- The ten-stage circle model supplies a nonzero exponent at π₂₀(S³).
  open import Cubical.Foundations.Function using (_∘_)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.HITs.Sn using (S₊∙; S₊)
  open import Cubical.Homotopy.Connected using (isConnectedFunSubtr)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
  open import Cubical.Data.Nat using (ℕ; suc)
  open import Cubical.Foundations.Equiv using (_≃_)
  open import Cubical.Homotopy.Connected using (isConnectedFun; isConnectedComp; isConnected→isConnectedFun)
  open import Cubical.HITs.Sn using (sphereConnected)
  open import Cubical.Data.Unit using (tt)
  import Cubical.HITs.Pushout as P
  open import StemSeven.CellCollapse using (collapse)
  open import StemSeven.WordBundle using (Rstage)
  open import StemSeven.MooreJamesCell using (R)
  open import CircleTenthSquare using (module Twenty)
  import StemSeven.MiddleOrder as Order
  import TenthCircleImage as Top
  open import FourteenThirdCircle using (module On)
  open import CircleFinite using (module Degree)
  open import StemSeven.EnhancedChain using (Enhanced)
  open import SevenIncidence using (Long)
  open import EightIncidence using (Model)
  open import CircleReach using (module From)
  import StemSeven.InitialDegree as Initial
  import CircleSixPair
  import NineIncidence as Nine

  G = π'Gr 19 (S₊∙ 3)
  Finite = Σ[ d ∈ ℕ ] ((x : fst G) → Period (suc d) G x)

  private
    module X = GroupStr (snd G)
    module D = Degree 18 using (Stage; V; bound; next; start)
    module At (s : Nine.Model) where
      module J = On s using (module A₉; module FiveOrder; module M)
      open Nine.Model s using (previous; a₁₇; a₁₈; compare)
      open Model previous using (earlier; a₁₅; a₁₆)
      open Long earlier using (e; a₁₁; a₁₂; a₁₃; a₁₄)
      module E = Enhanced e using (a₁₀; a₃; a₄; a₅; a₆; a₇; a₈; a₉)
      abstract
        stages : D.Stage J.A₉.B
        stages = D.next 14 8 a₁₆ a₁₇ (Nine.Model.pointed s)
          (D.next 12 7 a₁₄ a₁₅ (Model.pointed previous)
          (D.next 10 6 a₁₂ a₁₃ (Long.pointed earlier)
          (D.next 8 5 E.a₁₀ a₁₁ (CircleSixPair.On.pointed earlier)
          (D.next 6 4 E.a₈ E.a₉ J.FiveOrder.pointed
          (D.next 4 3 E.a₆ E.a₇ J.M.degree₄
          (D.next 2 2 E.a₄ E.a₅ J.M.degree₃
          (D.start 2 1 E.a₃ (Initial.On.pointed e))))))))

      open Nine.Stages using (attach; read; connected)
      dim = Top.On.dim s

      module With (a₁₉ : S₊ 19 → P.cofib a₁₈)
        (a₂₀ : S₊ 20 → P.cofib a₁₉) (k : P.cofib a₂₀ ≃ Rstage 10)
        (r : P.cofib a₂₀ → S₊ 20) (p : (x : P.cofib a₁₉) → r (P.inr x) ≡ collapse x) where
        module Ten = Order.On 17 a₁₈ dim a₁₉ (attach 18 a₁₈ dim) a₂₀ r p
          (read 10 k) (connected 10 k) 8 Twenty.equivalence Twenty.annihilate using (pointed)

        u : P.cofib a₁₉ → R
        u = read 10 k ∘ P.inr
        abstract
          conn : isConnectedFun 20 u
          conn = isConnectedComp _ _ 20 (isConnectedFunSubtr 20 2 _ (connected 10 k))
            (isConnectedFunSubtr 20 1 _ (Cubical.Homotopy.Connected.inrConnected 21 (λ _ → tt) a₂₀
              (isConnected→isConnectedFun 21 (sphereConnected 20))))

          factor : Finite
          factor = fst c , λ x → T.rec (X.is-set _ _) (λ { (v , t) →
            cong (pos (suc (fst c)) ℤ[ G ]·_) (sym t) ∙ snd c v })
            (From.reach 16 u conn x)
            where
            c : Σ[ d ∈ ℕ ] ((v : S₊ 19 → P.cofib a₁₉) →
              Period (suc d) G (D.V (fst ∘ u ∘ v)))
            c = D.bound (D.next 16 9 a₁₈ a₁₉ Ten.pointed stages) (fst ∘ u)

      abstract
        obtain : T.∥ Finite ∥₁
        obtain = T.map (λ { (a , b , h , f , q) → With.factor a b h f q }) (Nine.Stages.step 9 compare)

  abstract
    exponent : T.∥ Finite ∥₁
    exponent = T.rec T.squash₁ At.obtain Nine.stages

open import Cubical.Data.Nat using (ℕ; suc; _·_)
open import Cubical.Data.Fin.Base using (fzero; fone)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; GroupEquivDirProd)
open import StemSeven.TorsionTransfer using (inverse; module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
import StemSeven.CoprimeSplit as CRT
open import ChosenCharts using (C; _⊕_)
open import ThirteenLow using (module Hopf)
open import UnstableClient using (quaternionic)
open import RelativeMultiple using (Divisible)
open import PrimaryVanishing using (Free)
open import SeventeenSuspension using (G)
open import SeventeenJamesKernel using (c)
open SeventeenThirdFinite using () renaming (exponent to finite)
open import SeventeenThirdBinary using (module Bit)
open import KleinByKlein using (Model)
open import FourteenSevenEleven using (G₇; twenty-one-seven)
import SeventeenThirdBinary as Binary
import SeventeenThirdTernary as Ternary
import SeventeenThirdPrimes as Prime
import BoundedDivision
import OddTorsionTest
import ReducedOddPeriod
open IsGroupHom

P = Model ⊕ C 3
Q = G₇ ⊕ P

private
  module A = GroupStr (snd G)
  module M = CRT.On G c using (module Split; full)
  module E = M.Split 4 3 (inverse 4 3 3 2 refl) using (equivalence)
  module O = ReducedOddPeriod.On G 2 Binary.reduced using (odd)

  abstract
    free : (n : ℕ) → Divisible n G → Free n G
    free n m x t = T.rec (S.squash₂ _ _) (λ { (d , k) → BoundedDivision.On.cancel n G m d k x t }) finite

    odd : (r : ℕ) (x : fst G) → Period (suc (2 · r)) G x → Period 3 G x
    odd = OddTorsionTest.At.three G
      (λ p a b d → free p (Prime.Away.divide p a b d)) Ternary.reduced (free 5 Prime.five)

abstract
  exponent : (x : fst G) → Period 12 G x
  exponent x = multiply G x 3 4 ∙ T.rec (S.squash₂ _ _)
    (λ { (r , p) → odd r _ (p x) }) (O.odd finite)

module With (b : GroupEquiv Model Bit.group) where
  chart : GroupEquiv P G
  chart = compGroupEquiv (CRT.product b Ternary.chart)
    (compGroupEquiv E.equivalence (M.full 12 exponent))

  abstract
    first : (i : fst Model) → fst (fst chart) (i , fzero) ≡ fst (fst (fst b) i)
    first i = cong (fst (fst (fst b) i) A.·_) (cong fst (pres1 (snd Ternary.chart))) ∙ A.·IdR _

    ternary : fst (fst chart) ((fzero , fzero , fzero) , fone) ≡ fst (fst (fst Ternary.chart) fone)
    ternary = cong (A._· fst (fst (fst Ternary.chart) fone)) (cong fst (pres1 (snd b))) ∙ A.·IdL _

abstract
  twenty-three : T.∥ GroupEquiv P G ∥₁
  twenty-three = T.map With.chart Binary.chart

  twenty-two : T.∥ GroupEquiv P (π'Gr 19 (S₊∙ 2)) ∥₁
  twenty-two = T.map (λ e → compGroupEquiv e (Hopf.chart 17)) twenty-three

  twenty-one-four : T.∥ GroupEquiv Q (π'Gr 20 (S₊∙ 4)) ∥₁
  twenty-one-four = T.rec2 T.squash₁ (λ d e → T.∣ compGroupEquiv
    (GroupEquivDirProd d e) (quaternionic 19) ∣₁) twenty-one-seven twenty-three
