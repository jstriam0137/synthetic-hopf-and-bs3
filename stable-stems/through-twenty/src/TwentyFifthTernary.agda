{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TwentyFifthTernary where

-- The ternary part of π₂₅(S⁵) is cyclic of order three. The
-- orientation is prescribed on the second axis of the James fibre by
-- π₉(S³) and the stabilized α₁β₁ class on S¹⁰.

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T

private module JamesBoundarySquare where
  -- The connecting map lifts multiplication by p when its kernel
  -- comes from a p-divisible source and the preceding inclusion
  -- reflects p-torsion.
  open import Cubical.Algebra.Group.Base using (Group₀)
  open import StemSeven.TorsionTransfer using (Comm)
  open import Cubical.Data.Nat using (ℕ)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInIm; isInKer)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import MultipleLift using (Divides)
  open import RelativeMultiple using (Divisible)
  open import ThreeByThree using (Reflects)
  import CoprimeComparison

  module At (p : ℕ) {D A B X Y : Group₀} (c : Comm A)
      (i : GroupHom D A) (δ : GroupHom A B) (g : GroupHom B X) (d : GroupHom X Y)
      (exact : (x : fst A) → isInKer δ x → isInIm i x)
      (killed : (x : fst D) → isInKer δ (fst i x))
      (next : (x : fst B) → isInKer g x → isInIm δ x)
      (zero : (x : fst A) → isInKer g (fst δ x))
      (last : (x : fst X) → isInIm g x → isInKer d x) where
    private module R = CoprimeComparison.Along p c δ using (square)

    abstract
      square : Divisible p D → Reflects p d → Divides p δ
      square divide reflect = R.square
        (λ x e → T.rec T.squash₁ (λ { (v , t) → T.map
          (λ { (u , s) → fst i u ,
            sym (homPresℤ· i u (pos p)) ∙ cong (fst i) s ∙ t , killed u }) (divide v) })
          (exact x e))
        (λ y a → T.rec T.squash₁ (λ { (v , t) → next y
          (reflect _ (sym (homPresℤ· g y (pos p)) ∙ cong (fst g) (sym t) ∙ zero v)
            (last _ T.∣ y , refl ∣₁)) }) a)

private module TwentyRimAxes where
  -- Only the α₁β₁ coordinate survives doubling in the model for π₂₃ F.
  -- Use it both to bound the ternary quotient and to orient a detector.
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Nat using (snotz)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Data.Sigma using (≡-×)
  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'-comm)
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.MorphismProperties using
    (compGroupHom; GroupEquiv→GroupHom; invGroupEquiv; makeIsGroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import StemSeven.JamesReading using (module M)
  open import ChosenCharts using (C; _⊕_)
  open import RelativeMultiple using (Killed)
  open import PeriodCharts using (period)
  open import ThreeByThree using (send; Period)
  open import RimLocalizedHigher using () renaming (module D to A)
  open import RimPrimaryProduct using (P; module At)
  open import RimProductRealization using (Model)
  open import TwentyFifthSelection using (Upper; module Desc; module Read)
  open Read.Read using (K; D; E; F)
  open import TernaryRelativeCover using (Covers; module Axis; module U)
  open IsGroupHom

  module Given
    (e : GroupEquiv P D) (z : fst K) (three : Period 3 K z)
    (mark : fst (fst e) (((0 , tt) , (1 , tt)) , (0 , tt)) ≡ fst E z) where
    private
      proj : GroupHom P (C 3)
      proj = (λ x → snd (fst x)) , makeIsGroupHom (λ _ _ → refl)

    column = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv e)) proj

    abstract
      live : ¬ isInKer column (fst E z)
      live k = snotz (cong fst (sym (cong (fst proj) (retEq (fst e) (((0 , tt) , (1 , tt)) , (0 , tt))))
        ∙ cong (fst column) mark ∙ k))

      upper : Killed 2 A.U → (j : Model →∙ M.Q.fib) →
        ((x : fst F) → Covers (π'∘∙Hom 22 j) x) → Upper
      upper kill j cover = Axis.divide (π'-comm 21 {A = M.Q.fib}) (π'∘∙Hom 22 j) cover
        (fst A.β z) (send {n = 3} A.β z three) (At.multiple kill e z mark)

    module Above (high : GroupEquiv (C 3 ⊕ C 2) Desc.A)
      (hi : fst (fst high) ((1 , tt) , (0 , tt)) ≡ fst Desc.E z) where
      private
        a = GroupEquiv→GroupHom high
        i : GroupHom (C 3) (C 3 ⊕ C 2)
        i = (λ v → v , (0 , tt)) , makeIsGroupHom (λ _ _ → refl)
        m = compGroupHom i a

      abstract
        doubles : (x : fst Desc.A) → isInIm Desc.E (pos 2 ℤ[ Desc.A ]· x)
        doubles x = T.∣ pos (fst v) ℤ[ K ]· z , homPresℤ· Desc.E z (pos (fst v))
          ∙ cong (pos (fst v) ℤ[ Desc.A ]·_) (sym hi)
          ∙ sym (homPresℤ· m U.generator (pos (fst v))) ∙ cong (fst m) (U.generates v)
          ∙ cong (fst a) (≡-× refl (sym (period 1 1 (snd u))))
          ∙ homPresℤ· a u (pos 2) ∙ cong (pos 2 ℤ[ Desc.A ]·_) (secEq (fst high) x) ∣₁
          where
          u : fst (C 3 ⊕ C 2)
          u = invEq (fst high) x
          v : fst (C 3)
          v = pos 2 ℤ[ C 3 ]· fst u

open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (snotz)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
open import StemSeven.JamesReading using (module M)
open import ChosenCharts using (C; _⊕_)
open import UnstableClient using (quaternionic)
open import OddSphereFiniteness using (module Odd)
open import PeriodCharts using (period; along; both; times)
open import RelativeMultiple using (Divisible; Killed)
open import PrimeTransfer using (module Along)
open import RimShift using (module Lo; module Bound)
open import RimLocalizedHigher using (module B; module Given; bound₂₂)
open import RimLocalizedProduct using (Chart; connected; exists; twenty-three)
open import EighteenThirdTernary using (seven-period)
open import EighteenFifthWitness using (origin; module Low)
open import TwentyFifthCover public using (G; comm; r)
open import TwentyFifthSelection public using (module Primary)
import TwentyFifthSelection as Choice
import TwentyFifthCover

import TwentyLowTernary
open import SuspensionComposition using (iterate)
import AlphaBetaFive as AB
import SeventeenCubic
import SixteenFromFive
import StemComplete
import NineteenRimAxes
import NineteenThirdTernary
import ThirteenDescent
import ThirteenUpperCharts as Charts
import ThirteenOddSpheres as Product
import EighteenFifthWitness as Earlier
import RimPrimitive as P
import RimRetraction
import RimDesuspension
import DivisionRange

open IsGroupHom

module Hi = Bound.At 22 using (exact; exact-next; killed; zero; δ)
z = Product.Ten.generator
private
  module A = Along 3 (π'-comm 21 {A = S₊∙ 4}) (π'-comm 21 {A = M.stage})
    (M.Q.A→B 22) NineteenRimAxes.bottom NineteenThirdTernary.Four.reduced
  module R = JamesBoundarySquare.At 3 (π'-comm 22 {A = M.stage}) (M.Q.A→B 23) Hi.δ
    (M.Q.fib→A 22) (M.Q.A→B 22) Hi.exact Hi.killed Hi.exact-next Hi.zero
    (M.Q.Im-fib→A⊂Ker-A→B 22) using (square)
  module Col = TwentyRimAxes.Given Charts.OnEleven.chart z Product.Ten.three
    (Charts.OnEleven.odd ∙ sym (presinv (snd Choice.Read.Read.E) (fst (iterate 17 4 5) AB.second)))
    using (module Above; column; live; upper)
  module High = Col.Above Charts.OnThirteen.chart
    (Charts.OnThirteen.odd ∙ sym (presinv (snd Choice.Desc.E) (fst (iterate 17 4 5) AB.second)))
    using (doubles)

  abstract
    divides : Divisible 3 (π'Gr 23 (S₊∙ 4))
    divides = DivisionRange.along 3 (quaternionic 22) λ x →
      T.map2 (λ { (v , t) (w , u) → (v , w) , ≡-× t u })
        (SeventeenCubic.seven (fst x)) (TwentyLowTernary.divide (snd x))

    top : Killed 2 (π'Gr 24 (S₊∙ 13))
    top = along 2 StemComplete.Twelve.thirteen (period 1 1)

    six : Killed 6 Choice.Read.Read.K
    six = along 6 Charts.OnTen.chart (both {C 2} {C 3} 6 (period 1 3) (period 2 2))

    next : Killed 120 B.G
    next = bound₂₂ 120 seven-period (times {π'Gr 22 (S₊∙ 11)} 60 2
      (along 2 StemComplete.Twelve.eleven (period 1 1)))

    upper : Choice.Upper
    upper d y nz x t = T.rec T.squash₁ (λ { (j , c , h) →
      Col.upper SixteenFromFive.exponent j
        (Given.covers₂₃ connected j c h twenty-three 119 next) d y nz x t }) exists

    line : T.∥ Choice.Section ∥₁
    line = T.map (λ { (w , q) → w , RimRetraction.marked (RimDesuspension.Pair.j ∘∙ w) q })
      RimDesuspension.marked

    hit : T.∥ Σ[ v ∈ Choice.V ] fst P.p ∣ v ∣₂ ≡ fst P.E origin ∥₁
    hit = T.map (λ { (v , y , p , _) → v , p }) Earlier.represents

    initial : ¬ (origin ≡ 1π' 9)
    initial k = snotz (Low.detect 1 (GroupStr.·IdR (snd P.V) _ ∙ k))

    detects : (v : Choice.V) → fst P.p ∣ v ∣₂ ≡ fst P.E origin → Choice.Read.DetectsIn (C 3) ∣ v ∣₂
    detects v p g h a b s = P.At.For.detects b origin initial (s ∙ p) g h a

module Result = Choice.Given Hi.δ Lo.δ Bound.natural Lo.zero (R.square divides A.reflect)
  (TwentyFifthCover.Given.covers A.target top) (Odd.generated 1 19) upper
  ThirteenDescent.nine High.doubles six Col.column z Product.Ten.three Col.live
  line (fst P.E origin) hit detects
  using (Witness; chart; nonzero; order; reduced; represents; span; value)

open Result public using (value; order; nonzero; chart; span; reduced; Witness; represents)

marked : fst (fst (fst chart) fone) ≡ value
marked = GroupStr.·IdR (snd G) value

twenty-five-five : GroupEquiv (C 3) Primary.group
twenty-five-five = chart
