{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TwentyMiddleSizes where

-- Binary cardinalities from S⁷ through S¹⁵. The lower estimate on
-- S⁷ comes from the two preceding James cuts. Applying the same
-- estimates in reverse shows that every intervening bound is sharp.

private module TwentyTenBinaryBound where
  -- In the previous degree every value of W₁₀ has order dividing three.
  -- Thus the entire binary line of stem ten is in the image of H₁₁.
  -- The current column is covered by the order-four line on W₁₀(63ζ).

  private module TenBinaryRange where
    -- Tripling the coefficients acts by the identity when they have
    -- exponent two. The mixed column and the gap to the fourth word
    -- extend the binary comparison to degree 37.

    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Equiv using (idIsEquiv; isEquiv)
    open import Cubical.Functions.Embedding using (isEquiv→isEmbedding)
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
    open import Cubical.Homotopy.Connected using (isConnectedSubtr)
    open import Cubical.Foundations.Pointed using (pt)
    open import LoopDetection using (Mod; Killed)
    open import FibreCohomology using (fibre)
    open import TenLetterComparison using (James; Agreement)
    open import TenLetterRestriction using (V; high; module Domain)
    import TenLetterFibre
    import TenLetterColumns
    import TenLetterRestriction as R
    import TripleEM
    import TenLetterObstruction as Mixed
    import JamesColumnInterval

    module J = JamesColumnInterval.At 8 V high
    module On (h : James) (a : Agreement h) where
      open TenLetterFibre.On h a using (module F; module G; j; target)
      private
        module At (A : AbGroup ℓ-zero) (two : Killed 2 (AbGroup→Group A)) where
          module B = GroupStr (snd (AbGroup→Group A))
          module T = TripleEM.On A
          module D = J.On (fst h) A
          module Gap = D.Given (Domain.On.away A) (R.On.away A)

          abstract
            same : (x : fst A) → T.triple 0 x ≡ x
            same x = cong (x B.·_) (cong (x B.·_) (sym (B.·IdR x)) ∙ two x) ∙ B.·IdR x

            cubic : isEquiv (D.C.column 30)
            cubic = Mixed.On.thirty h (snd a) A (subst isEquiv (sym (funExt same)) (idIsEquiv _))

            all : D.C.Below 39
            all = Gap.block 2 (TenLetterColumns.On.below h (snd a) A , cubic)

      abstract
        acyclic : Mod 2 G.fib 37
        acyclic A two = fibre (fst j) (isConnectedSubtr 3 8 target) A 37
          (isEquiv→isEmbedding (R.restriction (fst h) refl (fst j) (λ _ → refl) A 38
            (J.On.C.embedding (fst h) A 39 (At.all A two)))) (pt F.fib)

  private module TwentyTenthBoundary where
    -- The involution of stem eleven is μη². Its first two factors
    -- map to zero under the preceding Whitehead column. The last η
    -- transfers this vanishing and cuts the next binary kernel in half.

    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Algebra.Group.Morphisms
    open import ThreeByThree using (send; Period)

    private module CyclicBinaryQuotient where
      -- A map from a cyclic group of order 2ʳm, m odd, that kills the
      -- middle element has binary image covered by C(2ʳ⁻¹). The same line
      -- works after composition with any homomorphism.

      open import Cubical.Foundations.Prelude
      open import Cubical.Data.Nat using (ℕ; suc; _·_; _^_; _+_)
      open import Cubical.Data.Fin.Base using (Fin; fone)
      open import Cubical.Data.Int.Base using (pos)
      open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
      open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; idGroupEquiv)
      open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
      open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
      open import StemSeven.TorsionTransfer using (Comm; Inverse)
      open import StemSeven.Cyclic120 using (module Chart)
      open import StemThree.CyclicPower using (module Generated)
      open import StemThree.TwoPrimaryReadout using (multiply)
      import CyclicPrimaryLine

      module At {G A : Group₀} (c : Comm G) (f : GroupHom G A) (a b k : ℕ)
        (e : GroupEquiv (ℤGroup/ suc k) G)
        (eq : (2 + (2 + (a + a))) · suc b ≡ suc k)
        (odd : Inverse (suc b) 2)
        (half : (x : fst G) → Period ((2 + a) · suc b) A (fst f x)) where
        module Whole = CyclicPrimaryLine.With (2 + (a + a)) b k e eq
        private module B = Whole.At odd
        private module X = GroupStr (snd A)
        u = fst f Whole.g

        abstract
          order : Period (2 + a) A u
          order = cong (pos (2 + a) ℤ[ A ]·_) (homPresℤ· f g (pos (suc b)))
            ∙ sym (multiply A (fst f g) (2 + a) (suc b)) ∙ half g
            where
            g : fst G
            g = Chart.generator k G e

        axis = Generated.hom A u (suc a) order

        abstract
          period : (j : Fin (2 + a)) → Period (2 + a) A (fst axis j)
          period j = send {n = 2 + a} axis j (Chart.period (suc a) _ idGroupEquiv j)

          cover : {W : Group₀} (i : GroupHom A W) (r : ℕ) (x : fst W) → Period (2 ^ r) W x →
            isInIm (compGroupHom f i) x → isInIm (compGroupHom axis i) x
          cover i r x t z = T.map (λ { (v , q) →
            let n = pos (fst v)
            in n ℤ[ ℤGroup/ (2 + a) ]· fone , cong (fst i) (homPresℤ· axis fone n
              ∙ cong (n ℤ[ A ]·_) (X.·IdR u) ∙ sym (homPresℤ· f Whole.g n)) ∙ q })
            (B.binary c (compGroupHom f i) r x t z)

    open import Cubical.Foundations.Prelude hiding (lift)
    open import Cubical.Foundations.Equiv using (invEq; secEq)
    open import Cubical.HITs.Sn.Base using (S₊∙)
    import Cubical.HITs.SetTruncation as ST
    open import Cubical.Homotopy.Group.Base using (π'-comm; π'∘∙Hom)
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
    open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
    open import StableStems.Range using (module Stem)
    open import StemSeven.TorsionTransfer using (two)
    open import LowProducts using (η)
    open import SuspensionComposition using (iterate; raise)
    open import MuProduct using (μη; μη²; μη²-computes; module Right)
    open import NineClassification using (μ)
    open import ChosenCharts using (module All)
    open import RimProjection using (complete)
    open import TwentyRimTransfer using (A; c)
    import AdjointWhiteheadImage

    import CyclicImageExponent
    import ElevenComplete as Z
    import ElevenCoordinates
    import MuClassification as M
    import NineteenTenBoundary as Old
    import NineKernel
    import RightSuspension
    import StemSeven.EtaPre as Pre
    open IsGroupHom

    module J = AdjointWhiteheadImage.At 8
    E₁₀ = suspMapπ'Hom {A = S₊∙ 10} 29
    P₁₀ = π'∘∙Hom 29 J.W.w
    G = Stem.G 11 6
    private
      module R = RightSuspension.Along 21 22 12 (η 19)
      module D = Pre.With (raise 22 21 6 (η 19))
      up = iterate 23 12 6
      action = compGroupHom up P₁₀
      before = iterate 21 11 7

      abstract
        lift : (m : M.Candidate) → isInKer Old.P (fst before (μη m))
        lift m = Old.mono 1 _ (send {n = 2} Old.P _ (send {n = 2} before _
          (Right.twice (S₊∙ 12) 18 (fst (iterate 19 10 1) (μ m)))))
          (NineKernel.James.Degree.killed 8 27 (fst before (μη m)))

        vanishes : isInKer action μη²
        vanishes = T.rec (ST.squash₂ _ _) (λ m →
          cong (fst action) (μη²-computes m)
          ∙ cong (fst P₁₀) (R.natural 6 (fst (iterate 21 11 1) (μη m)))
          ∙ D.commute J.W.w (fst before (μη m))
          ∙ cong (fst (D.At.by (S₊∙ 10))) (lift m)
          ∙ pres1 (snd (D.At.by (S₊∙ 10)))) M.exists

        half : (x : fst (Stem.G 11 0)) → Period 252 (A 10) (fst action x)
        half x = T.rec2 (ST.squash₂ _ _) (λ d r →
          CyclicImageExponent.At.bound (π'-comm 22 {A = S₊∙ 13}) 503 (Z.chart d r) action 252
            (cong (fst action) (ElevenCoordinates.At.half d r) ∙ vanishes) x) Z.exists Z.roots

    abstract
      period : (x : fst G) → Period 252 (A 10) (fst P₁₀ x)
      period x = let e = fst (Stem.stabilize 11 6)
        in subst (λ u → Period 252 (A 10) (fst P₁₀ u)) (secEq e x) (half (invEq e x))

    module Axis = CyclicBinaryQuotient.At (π'-comm 28 {A = S₊∙ 19}) P₁₀ 2 62 503
      (All.eleven complete 6) refl (two 31) period
    open Axis public using (axis; order; u)

  open import Cubical.Foundations.Prelude
  open import Cubical.Data.Nat using (ℕ; _^_; _+_)
  open import Cubical.Data.Nat.Order using (≤SumLeft; ≤SumRight)
  open import Cubical.Data.Fin.Base using (Fin)
  open import Cubical.Data.FinSet.Properties using (isFinSet→Discrete)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Connected using (isConnectedSubtr)
  open import Cubical.Homotopy.Group.Base using (π'Gr)
  open import Cubical.Algebra.Group.Morphisms
  open import StemSeven.TorsionTransfer using (two)
  open import StemThree.FiniteFamilyBound using (source-bound; isPropBound)
  open import StemThree.BoundTransfers using (fin-bound)
  open import ThreeByThree using (send; Period)
  open import PrimaryHeight using (cancel)
  open import BinaryAscent using (Lower; advance)
  open import BinaryBounds using (Upper; Image)
  open import BinaryDescent using (module Step)
  open import KernelLabels using (Reach; widen)
  open import OddSphereFiniteness using (module Odd)
  open import TenLetterComparison using (James; Agreement; extension)
  open import TwentyRimTransfer using (A; c)
  open TwentyTenthBoundary public using (E₁₀; P₁₀; module J; axis; module Axis)
  open import TwentyElevenTransfer using (eleven)
  import TenLetterFibre

  import BinaryKernelBound
  import BinaryReach
  import BinaryJamesRange
  import BinaryJamesFamilies
  import CyclicPrimaryLine as Line
  import NineteenTenBoundary as Old
  import StableTripleSuspension
  import TenthComplete
  import NineKernel
  import TwentyNineTransfer

  module R = Step (c 10) (c 11) E₁₀
  module B = BinaryKernelBound.At (c 10) E₁₀
  module Ten = Line.With 0 2 5 (TenthComplete.stable 9) refl

  module On (h : James) (a : Agreement h) where
    open TenLetterFibre.On h a using (module G; module F; j; eighteen; connected)
    private
      abstract
        low : isSurjective (G.A→B 18)
        low y = G.Ker-B→fib⊂Im-A→B 17 y (isContr→isProp eighteen _ _)

    module U = J.On h j (λ _ → refl) low
    module Before = U.Degree 27 (StableTripleSuspension.At.onto 10 6)
    module Current = U.Degree 28 (StableTripleSuspension.At.onto 11 5)
    module Low = BinaryJamesFamilies.At (S₊∙ 10) (S₊∙ 20) h j (λ _ → refl) 26
      (isConnectedSubtr 4 25 connected) (BinaryJamesRange.below G.fib 29 8 (TenBinaryRange.On.acyclic h a))
    module High = BinaryJamesRange.At (S₊∙ 10) (S₊∙ 20) h j (λ _ → refl) 27
      (isConnectedSubtr 4 25 connected) (BinaryJamesRange.below G.fib 30 7 (TenBinaryRange.On.acyclic h a))
    module Detect = High.Count TwentyNineTransfer.bounded
    H₁₁ = Low.H
    open Current.H public using (annihilate)

    private
      abstract
        odd : (x : fst Low.B) → Period 3 (π'Gr 28 F.fib) (fst Low.d x)
        odd x = T.rec (ST.squash₂ _ _) (λ { (v , t) →
          subst (Period 3 (π'Gr 28 F.fib)) t (send {n = 3} Low.i _
            (Old.kernel _ (NineKernel.James.Degree.killed 8 27 v))) })
          (Before.image _ (F.Im-B→fib⊂Ker-fib→A 28 _ T.∣ fst Low.V.down x , refl ∣₁))

        twice : (x : fst Low.B) → Period 2 Low.B x → isInKer Low.d x
        twice x p = cancel {π'Gr 28 F.fib} 3 2 (two 1) _ (odd x) (send {n = 2} Low.d x p)

    abstract
      hopf : (i : Fin 2) → Reach H₁₁ (fst Ten.line i)
      hopf i = BinaryReach.lift (c 11) H₁₁ 1 _ (Ten.member i)
        (Low.exact _ (twice _ (Ten.member i))) (Odd.bounded 4 19)

      image : Image 16 (c 10) E₁₀
      image = R.factor H₁₁ annihilate 1 16 eleven Ten.family hopf

      cover : (r : ℕ) (x : fst (A 10)) → Period (2 ^ r) (A 10) x →
        isInKer E₁₀ x → isInIm axis x
      cover r x t z = T.map (λ { (i , p) → i ,
        cong fst (Detect.monic (2 + r)
          {x = fst axis i , widen (A 10) 2 (2 + r) ≤SumLeft _ (Axis.period i)}
          {y = x , widen (A 10) r (2 + r) ≤SumRight x t} p) })
        (Axis.cover High.i r _ (send {n = 2 ^ r} High.i x t) (Current.kernel x z))

  abstract
    cover : (r : ℕ) (x : fst (A 10)) → Period (2 ^ r) (A 10) x →
      isInKer E₁₀ x → isInIm axis x
    cover r x t z = T.rec T.squash₁ (λ { (h , p) → On.cover h p r x t z }) extension

    kernel : B.BoundAt 4
    kernel = B.bound 4 (fst axis) cover (source-bound (fst axis) (fin-bound 4))

    ten : Upper {A 10} 64 (c 10)
    ten r = T.rec (isPropBound _ _) (λ { (h , p) →
      R.extend 16 4 (fst axis) (On.image h p) cover (source-bound (fst axis) (fin-bound 4)) r }) extension

    eleven-low : Lower {A 10} 64 (c 10) → Lower {A 11} 32 (c 11)
    eleven-low b = T.rec T.squash₁ (λ { (h , p) →
      advance (c 10) (c 11) E₁₀ (On.H₁₁ h p) (On.annihilate h p) 4 16 2 kernel
        (isFinSet→Discrete (Odd.finite 4 19)) b Ten.family (On.hopf h p) }) extension

open import BinaryAscent using (Lower)
open import BinaryBounds using (Upper)
open import BinarySaturation using (Size; module At)
open import TwentyRimBound public using (A; c; thirteen; fourteen)
open import TwentyStableImage public using (fifteen)
open import TwentyTwelveColumn public using (twelve)
open import TwentyElevenTransfer public using (eleven)
open TwentyTenBinaryBound public using (ten)
import TwentyNineTransfer
import TwentyEightNine as Column

abstract
  nine : Upper {A 9} 8 (c 9)
  nine = TwentyNineTransfer.nine ten

  eight : Upper {A 8} 8 (c 8)
  eight = Column.FromEight.upper 8 nine

  seven : Upper {A 7} 8 (c 7)
  seven = Column.FromSeven.upper 8 eight

module From (seven-low : Lower {A 7} 8 (c 7)) where
  abstract
    eight-low : Lower {A 8} 8 (c 8)
    eight-low = Column.FromSeven.lower 8 seven-low

    nine-low : Lower {A 9} 8 (c 9)
    nine-low = Column.FromEight.lower 8 eight-low

    ten-low : Lower {A 10} 64 (c 10)
    ten-low = TwentyNineTransfer.ten-low nine-low

    eleven-low : Lower {A 11} 32 (c 11)
    eleven-low = TwentyTenBinaryBound.eleven-low ten-low

    twelve-low : Lower {A 12} 256 (c 12)
    twelve-low = TwentyElevenTransfer.twelve-low eleven-low

    thirteen-low : Lower {A 13} 64 (c 13)
    thirteen-low = TwentyTwelveColumn.thirteen-low twelve-low

    fourteen-low : Lower {A 14} 128 (c 14)
    fourteen-low = TwentyRimBound.B.fourteen-low thirteen-low

    fifteen-low : Lower {A 15} 8 (c 15)
    fifteen-low = TwentyRimBound.fifteen-low fourteen-low

    seven-size : Size 8 (A 7)
    seven-size = At.size (c 7) 8 seven seven-low

    eight-size : Size 8 (A 8)
    eight-size = At.size (c 8) 8 eight eight-low

    nine-size : Size 8 (A 9)
    nine-size = At.size (c 9) 8 nine nine-low

    ten-size : Size 64 (A 10)
    ten-size = At.size (c 10) 64 ten ten-low

    eleven-size : Size 32 (A 11)
    eleven-size = At.size (c 11) 32 eleven eleven-low

    twelve-size : Size 256 (A 12)
    twelve-size = At.size (c 12) 256 twelve twelve-low

    thirteen-size : Size 64 (A 13)
    thirteen-size = At.size (c 13) 64 thirteen thirteen-low

    fourteen-size : Size 128 (A 14)
    fourteen-size = At.size (c 14) 128 fourteen fourteen-low

    fifteen-size : Size 8 (A 15)
    fifteen-size = At.size (c 15) 8 fifteen fifteen-low
