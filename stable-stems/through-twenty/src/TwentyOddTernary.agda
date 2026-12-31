{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TwentyOddTernary where

-- The normalized fifth-sphere element propagates by double
-- suspension to every odd sphere from S⁵ and to the stable group.
-- In particular its image has order three in the stable stem.

open import Cubical.Foundations.Prelude

private module TwentyEleventhTernary where
  -- The cubic cofibre of S¹⁰ is spherical in the two degrees
  -- needed here. Its bottom is torsion-free and the next group is
  -- binary, so double suspension transports the full ternary line.

  private module EleventhColumn where
    -- The quotient of ΩS¹¹ by its first two James stages starts with
    -- one 30-cell. The cubic integral coordinate and the next four
    -- cohomology gaps verify the comparison through π₃₄.

    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.Isomorphism using (Iso; invIso; isoToEquiv)
    open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
    open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
    open import Cubical.HITs.Wedge using (fold⋁)
    import Cubical.HITs.PropositionalTruncation as T
    import Cubical.HITs.SetTruncation as S
    open import Cubical.Homotopy.Connected
    open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
    open import Cubical.Algebra.AbGroup.Base using (AbGroup)
    open import TenLetterRestriction using (U; module Domain)
    import IntegralWordCoordinate
    import StemSeven.JamesStage
    import SyntheticGeometry.Cellular.HomotopyDimension as Dim
    import ColumnRange
    import CofibreGapMap

    module M = StemSeven.JamesStage.At 8 using (module J₂; read; read-connected; stage)
    private
      widen : {n : ℕ} {X : Type₀} (k : ℕ) → Dim.Dimension ℓ-zero n X → Dim.Dimension ℓ-zero (k + n) X
      widen zero d = d
      widen (suc k) d = Dim.weaken (widen k d)

      abstract
        dimension : Dim.Dimension ℓ-zero 28 (typ M.stage)
        dimension = widen 8 (Dim.pushout 19 (λ _ → tt) (fold⋁ ∘ M.J₂.W)
          (Dim.along-equiv (isoToEquiv (invIso (IsoSphereJoin 9 9))) (Dim.sphere 19))
          (widen 20 Dim.unit) (widen 10 (Dim.sphere 10)))

        stage : isConnected 11 (typ M.stage)
        stage = connectedFunPresConnected 11 {f = fst M.read}
          (isConnectedPath 11 (sphereConnected 11) _ _) (isConnectedFunSubtr 11 19 _ M.read-connected)

        gap : (k m : ℕ) → m + (3 + k) ≡ 11 → ColumnRange.Gap (30 + suc k) U
        gap k m e A f = T.map (pt (EM∙ A (30 + suc k)) ,_)
          (Iso.fun S.PathIdTrunc₀Iso (isContr→isProp (Domain.On.away A 3 k m e)
            S.∣ f ∣₂ S.∣ (λ _ → pt (EM∙ A (30 + suc k))) ∣₂))

      module Basis = IntegralWordCoordinate.At.With 6 tt Domain.encode 2 using (basis; coordinate)
      module Model = ColumnRange.At 26 (fst M.read) dimension M.read-connected
        Basis.coordinate Basis.basis (gap 0 8 refl) (gap 1 7 refl) (gap 2 6 refl) (gap 3 5 refl)
        using (cover)

    module Relative = CofibreGapMap.At 10 29 stage M.read M.read-connected
    open Relative public using (Y; j; connected; agrees) renaming (gap to comparison)

    abstract
      cover : T.∥ Σ[ g ∈ (S₊∙ 30 →∙ Y) ] isConnectedFun 35 (fst g) ∥₁
      cover = Model.cover

  private module TwentyTenTransfer where
    -- Descend the odd James splitting to the two-letter stage on S¹⁰.
    -- The S¹⁹ rim covers twice every fibre class in the relevant degrees.
    -- At the lower end its projection is injective on 3-torsion.

    open import Cubical.Data.Int.Base using (pos)

    private module TenthRimGap where
      -- The quotient of the S¹⁹ rim is stably S²⁸ in the two degrees
      -- controlling the twentieth stem. Its first two stems are binary.

      open import Cubical.Foundations.Pointed
      open import Cubical.Foundations.Function using (_∘_)
      open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
      open import Cubical.Data.Unit using (tt)
      open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
      open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
      open import Cubical.HITs.Susp using (toSuspPointed; Susp∙; Susp^')
      open import Cubical.HITs.Wedge using (fold⋁)
      open import Cubical.Homotopy.Loopspace using (Ω→)
      open import Cubical.Homotopy.Connected
      open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
      open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
      open import Cubical.Algebra.Group.Base using (GroupStr)
      open import Cubical.Algebra.Group.Morphisms using (isSurjective; isInIm)
      open import StemSeven.NineRunExcision using (up; c-up; cf-up)
      open import HopfKernel.AttachmentKernel using (post-surjective)
      open import CofibrePowers using (Power; based; along; onto; module Cut)
      open import RelativeMultiple using (Killed)
      import JamesRimQuotient
      import DesuspendPowers

      module R = JamesRimQuotient.At 8 using (module M; Q; W; connected; quotient)
      open R using (module M; W)
      F = M.Q.fib

      private
        d : S₊∙ 9 →∙ W
        d = Ω→ M.bottom ∘∙ toSuspPointed (S₊∙ 9)

        b : isConnectedFun 20 (fst M.bottom)
        b = inrConnected 20 (λ _ → tt) (fold⋁ ∘ M.J₂.W)
          (isConnected→isConnectedFun _ (isConnectedRetractFromIso 20 (IsoSphereJoin 9 9)
            (sphereConnected 19)))

        Y = Susp∙ (Susp^' 19 (typ W))
        f : S₊∙ 29 →∙ Y
        f = up 20 (fst d) , refl
        abstract
          connected : isConnectedFun 18 (fst d)
          connected = isConnectedComp _ _ 18 (isConnectedFunSubtr 18 1 _ (isConnectedΩ→ 19 M.bottom b))
            (isConnectedσ 8 (sphereConnected 9))

          raised : isConnectedFun 38 (fst f)
          raised = cf-up 20 18 _ connected

          cy : isConnected 2 (typ Y)
          cy = isConnectedSubtr 2 18 (c-up 20 0 (isConnectedZero (typ W)))

          first : Killed 2 (π'Gr 29 (S₊∙ 29)) → Power 28 2 (typ R.Q)
          first k = DesuspendPowers.down 1 27 28 2 R.connected (25 , refl)
            (along 29 2 R.quotient (based 29 2 {X = Y} cy (onto (π'∘∙Hom 29 f) 2
              k (post-surjective 29 f (isConnectedFunSubtr 31 7 _ raised)))))

          second : Killed 2 (π'Gr 30 (S₊∙ 29)) → Power 29 2 (typ R.Q)
          second k = DesuspendPowers.down 1 27 29 2 R.connected (24 , refl)
            (along 30 2 R.quotient (based 30 2 {X = Y} cy (onto (π'∘∙Hom 30 f) 2
              k (post-surjective 30 f (isConnectedFunSubtr 32 6 _ raised)))))

        module K = Cut 28 19 11 refl M.rim (sphereConnected 19)
          (isConnectedFunSubtr 12 16 _ M.rim-connected) using (lift)
        module H = Cut 29 19 12 refl M.rim (sphereConnected 19)
          (isConnectedFunSubtr 13 15 _ M.rim-connected) using (lift)

      abstract
        previous : Killed 2 (π'Gr 29 (S₊∙ 29)) → (x : π' 29 F) →
          isInIm (π'∘∙Hom 28 M.rim) (pos 2 ℤ[ π'Gr 28 F ]· x)
        previous k = K.lift 2 (first k)

        current : Killed 2 (π'Gr 30 (S₊∙ 29)) → (x : π' 30 F) →
          isInIm (π'∘∙Hom 29 M.rim) (pos 2 ℤ[ π'Gr 29 F ]· x)
        current k = H.lift 2 (second k)

    open import Cubical.HITs.Sn.Base using (S₊∙)
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
    open import Cubical.Algebra.Group.Morphisms
    open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import StableSecond using (second-stem)
    open import StableStems.ClassicalLow using (first)
    open import StemSeven.Cyclic120 using (module Chart)
    open import StemSeven.TorsionTransfer using (inverse)
    open import MultipleLift using (Divides)
    open TenthRimGap using (module R; previous; current)
    import TenthComplete
    import OddJamesPrimary
    import DropSecondAxis
    import NineKernel

    module Axes = OddJamesPrimary.Odd 3 1 19
    open Axes public using (E; pair; kill)
      renaming (Low to X; High to D; Target to Y; axis to P; square to split)
    open R using (module M)
    Z = π'Gr 29 M.stage
    j = M.Q.A→B 29
    f = compGroupHom E j

    private
      module Earlier = OddJamesPrimary.Odd 3 1 18 using (module J; E; axis; test)
      module Low = DropSecondAxis.Test 3 Earlier.J.comm Earlier.E Earlier.axis Earlier.test
        using (right)
      module Fibre = DropSecondAxis.Fibre 3 2 2 (π'∘∙Hom 28 M.rim) (M.Q.fib→A 28)
        Earlier.axis (NineKernel.James.Degree.agrees 8 27) Low.right
        (Chart.period 5 _ (TenthComplete.stable 7)) (inverse 3 4 1 1 refl)
        (previous (Chart.period 1 _ (first 26))) using (reflect)

      s = π'∘∙Hom 29 M.rim
      d = M.Q.B→fib 28
      top = NineKernel.James.Degree.agrees 8 28
      abstract
        zero : (x : fst D) → isInKer j (fst P x)
        zero x = M.Q.Im-fib→A⊂Ker-A→B 29 _ T.∣ fst s x , top x ∣₁

        detect : (x : fst Y) → isInKer j x → isInIm P (pos 2 ℤ[ Y ]· x)
        detect x k = T.rec T.squash₁ (λ { (v , t) → T.map
          (λ { (a , e) → a , sym (top a) ∙ cong (fst (M.Q.fib→A 29)) e
            ∙ homPresℤ· (M.Q.fib→A 29) v (pos 2) ∙ cong (pos 2 ℤ[ Y ]·_) t })
          (current (Chart.period 1 _ (second-stem 25)) v) }) (M.Q.Ker-A→B⊂Im-fib→A 29 x k)

        saturated : (y : fst Z) → isInIm j (pos 3 ℤ[ Z ]· y) → isInIm j y
        saturated y t = M.Q.Ker-B→fib⊂Im-A→B 28 y (Fibre.reflect (fst d y)
          (sym (homPresℤ· d y (pos 3)) ∙ M.Q.Im-A→B⊂Ker-B→fib 28 _ t)
          (M.Q.Im-B→fib⊂Ker-fib→A 28 _ T.∣ y , refl ∣₁))

      module Step = DropSecondAxis.Along 2 Axes.J.comm E P j split zero detect saturated using (drop)

    abstract
      square : Divides 3 f
      square = Step.drop

  open import Cubical.Data.Fin.Base using (fone)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.Connected using (isConnectedFunSubtr)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
  open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
  open import StableStems.ClassicalLow using (first)
  open import StemSeven.TorsionTransfer using (module Torsion; inverse)
  open import StemSeven.Cyclic120 using (module Chart)
  open import ChosenCharts using (C)
  open import PrimeTransfer using (module Along)
  open import MultipleLift using (Divides)
  import JamesColumnRange
  import JamesColumnStep
  module Column = EleventhColumn using (agrees; comparison; connected; cover; j)
  import SphereLoopGenerator
  import TwentyNinthTernary as Lower

  module A = JamesColumnStep.At 8 27
  E² = A.step
  G = π'Gr 30 (S₊∙ 11)
  comm = π'-comm 29 {A = S₊∙ 11}
  module Primary = Torsion G comm 3 using (group)
  private
    module Transfer = JamesColumnRange.At.On 8 27 Column.j Column.comparison Column.agrees
      (isConnectedFunSubtr 32 7 _ Column.connected) using (transfer)

  abstract
    square : Divides 3 E²
    square x y t = T.rec T.squash₁ (λ { (g , c) → Transfer.transfer g
      (isConnectedFunSubtr 32 3 _ c) 2 (inverse 2 3 1 1 refl)
      (SphereLoopGenerator.free 29 2) (Chart.period 1 _ (first 27)) TwentyTenTransfer.square x y t }) Column.cover

  private module Through = Along 3 Lower.comm comm E² square Lower.reduced
  open Through public using (equivalence; reduce) renaming (target to reduced)

  chart : GroupEquiv (C 3) Primary.group
  chart = compGroupEquiv Lower.chart equivalence

  generator = fst E² Lower.generator

  marked : fst (fst (fst chart) fone) ≡ generator
  marked = cong (fst E²) Lower.marked

  thirty-one-eleven : GroupEquiv (C 3) Primary.group
  thirty-one-eleven = chart

open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; GroupEquiv→GroupHom; invGroupEquiv)
open import StemSeven.TorsionTransfer using (module Torsion; inverse)
open import StableStems.Range using (module Stem)
open import PrimeTransfer using (Reduced; module Along; module Powers)
open import MultipleLift using (module By)
open import ChosenCharts using (C)
import OddWordRange as W
import SuspensionDivision
import TwentyFifthTernary as Lower
import TwentySeventhTernary
import TwentyNinthTernary

module Five where
  open Lower public using (G; comm; module Primary; chart; reduced; marked)
    renaming (value to generator)
  open Powers 3 G reduced public using (reduce)

module Seven = TwentySeventhTernary
module Nine = TwentyNinthTernary
module Eleven = TwentyEleventhTernary
module D = SuspensionDivision.At 3 29 10
module R = Stem 20 using (G; dimension; stabilize; step)

private
  u = inverse 3 2 2 1 refl

abstract
  thirteen : D.Test 1
  thirteen = W.At.divides 19 8 3 tt (W.one u)

  fifteen : D.Test 2
  fifteen = D.step 1 thirteen (W.At.divides 19 10 3 tt (W.one u))

  seventeen : D.Test 3
  seventeen = D.step 2 fifteen (W.At.divides 19 12 3 tt (W.one u))

  nineteen : D.Test 4
  nineteen = D.step 3 seventeen (W.At.divides 19 14 3 tt (W.one u))

  twenty-one : D.Test 5
  twenty-one = D.step 4 nineteen (W.At.divides 19 16 3 tt (W.one u))

  twenty-three : D.Test 6
  twenty-three = D.step 5 twenty-one (W.At.divides 19 18 3 tt (W.one u))

module On (r : ℕ) (t : D.Test r) where
  G = D.G r
  comm = D.comm r
  module A = D.AtStep r t Eleven.reduced
  module Primary = Torsion G comm 3
  open A public using (equivalence; reduce) renaming (target to reduced)

  chart : GroupEquiv (C 3) Primary.group
  chart = compGroupEquiv Eleven.chart equivalence

  generator = fst (D.E r) Eleven.generator

  marked : fst (fst (fst chart) fone) ≡ generator
  marked = cong (fst (D.E r)) Eleven.marked

module Thirteen    = On 1 thirteen
module Fifteen     = On 2 fifteen
module Seventeen   = On 3 seventeen
module Nineteen    = On 4 nineteen
module TwentyOne   = On 5 twenty-one
module TwentyThree = On 6 twenty-three using (chart; comm; generator; marked; reduced)

module Stable where
  G = R.G 0
  comm = π'-comm 40 {A = S₊∙ 22}
  module Primary = Torsion G comm 3
  E = invGroupEquiv (R.step 0)
  module B = Along 3 TwentyThree.comm comm (GroupEquiv→GroupHom E)
    (By.equivalence 3 E) TwentyThree.reduced
  open B public using (equivalence; reduce) renaming (target to reduced)

  chart : GroupEquiv (C 3) Primary.group
  chart = compGroupEquiv TwentyThree.chart equivalence

  generator = fst (fst E) TwentyThree.generator

  marked : fst (fst (fst chart) fone) ≡ generator
  marked = cong (fst (fst E)) TwentyThree.marked

module Sphere (k : ℕ) where
  G = R.G k
  comm = π'-comm (k + 40) {A = S₊∙ (R.dimension k)}
  module Primary = Torsion G comm 3
  module B = Along 3 Stable.comm comm (GroupEquiv→GroupHom (R.stabilize k))
    (By.equivalence 3 (R.stabilize k)) Stable.reduced
  open B public using (equivalence; reduce) renaming (target to reduced)

  chart : GroupEquiv (C 3) Primary.group
  chart = compGroupEquiv Stable.chart equivalence

  generator = fst (fst (R.stabilize k)) Stable.generator

  marked : fst (fst (fst chart) fone) ≡ generator
  marked = cong (fst (fst (R.stabilize k))) Stable.marked

stable : (k : ℕ) → GroupEquiv (C 3) (Sphere.Primary.group k)
stable = Sphere.chart
