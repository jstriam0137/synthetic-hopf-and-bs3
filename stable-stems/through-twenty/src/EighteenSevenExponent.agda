{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenSevenExponent where

private module EighteenSevenHeight where
  -- Propagate the number of involutions before choosing any
  -- generator. Each of the last three groups has exponent at most
  -- eight. A class of order eight on S⁷ then lifts through both steps.

  open import Cubical.Foundations.Prelude

  private module EighteenFifthBits where
    import Cubical.HITs.PropositionalTruncation as T
    open import BinarySaturation using (Size)
    import BinaryInvolutions

    private module EighteenFifthInvolutions where
      -- Among 128 involutions on S⁴, at most 16 lie in the kernel.
      -- Its boundary labels are unique because the upper bound is sharp.
      open import Cubical.Foundations.Equiv using (invEq; retEq)
      open import Cubical.Data.Nat using (ℕ; _^_)
      open import Cubical.Algebra.Group.Base using (Group₀)
      open import Cubical.Algebra.Group.Morphisms
      open import Cubical.Algebra.Group.MorphismProperties
      open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
      open import StemSeven.TorsionTransfer using (Comm; module Torsion)
      open import StemThree.BoundTransfers using (fin-bound; equivalence-bound)
      open import StemThree.FiniteFamilyBound using (Bound)
      open import ThreeByThree using (Period)
      open import ChosenCharts using (C; _⊕_)
      open import FifteenBinaryAxes using (Z; all)
      open import KleinByKlein using (Model)
      open import BinaryBounds using (Image)
      open import BinaryAscent using (Lower)
      open import InvolutionKeys using (Keys; two; four; eight; product)
      import InvolutionKeys as Keys₀
      import BinaryLevelStep
      import BinaryFullKernel
      open import KernelLabels using (restricted)

      labels : Keys Z 16
      labels = product eight (product (product two two) two)

      values : Keys (Z ⊕ Model) 128
      values = product labels (product four (product two two))

      module At {G H : Group₀} (c : Comm G) (d : Comm H) (f : GroupHom G H)
        (lower : Lower {G} 1024 c) (small : Image 16 c f)
        (edge : GroupHom Z G)
        (cover : (r : ℕ) (x : fst G) → Period (2 ^ r) G x → isInKer f x → isInIm edge x) where
        module A = BinaryInvolutions.Along {G} c
        module B = BinaryInvolutions.Along {H} d using (Involutions)
        module K = BinaryFullKernel.At c f 15 64 lower small using (monic)
        module V = Torsion G c 8 using (group; scale)
        module P = BinaryLevelStep.At c d f (trivGroupHom {H = H}) (λ _ → refl)
          16 8 1 (BinaryLevelStep.unit H) using (involutions)

        private
          forget : GroupHom V.group G
          forget = fst , makeIsGroupHom (λ _ _ → refl)
          mono : isInjective edge
          mono = K.monic edge (equivalence-bound all (fin-bound 64)) cover
          bound : Bound 16 (Ker (restricted c f 1))
          bound = Keys₀.Along.bound labels c edge mono f (cover 1)

        abstract
          family : GroupEquiv (Z ⊕ Model) V.group → Size 32 H → B.Involutions 8
          family e t = P.involutions 32 t bound T.∣ Keys₀.Along.family values c put inject ∣₁
            where
            put : GroupHom (Z ⊕ Model) G
            put = compGroupHom (GroupEquiv→GroupHom e) forget
            inject : isInjective put
            inject x z = isMono→isInjective (GroupEquiv→GroupHom e)
              (λ {i} {j} p → sym (retEq (fst e) i) ∙ cong (invEq (fst e)) p ∙ retEq (fst e) j)
              x (kerGroup≡ V.scale z)

    open import EighteenFourthBinaryImage using (A₄; c₄; E₄)
    open import EighteenSixExact using (A₅; c₅)
    open import EighteenFourthOrder using (four; fourth)
    open import FifteenMiddle using (twenty-four-nine)
    import BinaryBounds
    import FiveJames
    import EighteenFourthKernel as K
    import EighteenFourthBinaryImage as H
    module Bits = EighteenFifthInvolutions using (module At)

    module Five = BinaryInvolutions.Along {A₅} c₅ using (Involutions; upper)

    abstract
      bits : Size 32 A₅ → Five.Involutions 8
      bits n = T.rec2 T.squash₁ (λ { (h , p) e →
        T.rec T.squash₁ (λ q → Bits.At.family c₄ c₅ E₄ four (H.On.image h p top)
          (K.On.edge h p e) (K.On.cover h p e) q n) (fourth top) })
        FiveJames.extension twenty-four-nine
        where
        top : BinaryBounds.Upper {A₅} 32 c₅
        top = Five.upper 32 n

  private module EighteenSevenInvolutions where
    -- The two incoming boundary labels leave at least sixteen
    -- different images under suspension.
    open import Cubical.Data.FinSet.Properties using (isFinSet→Discrete)
    import Cubical.HITs.PropositionalTruncation as T
    open import StemThree.FiniteFamilyBound using (source-bound)
    open import StemThree.BoundTransfers using (fin-bound)
    open import OddSphereFiniteness using (module Odd)
    open import BinaryAscent using (Lower)
    open import EighteenSixExact using (A₆; c₆; finite)
    open import EighteenEightBound using (A₇; c₇)
    open import EighteenSixBound using (E₆; module On; module Cup)
    import SevenRestriction as R
    import BinaryKernelBound

    open import Cubical.Algebra.Group.MorphismProperties using (trivGroupHom)
    open import BinarySaturation using (Size)
    open import BinaryInvolutions using (Large)
    import BinaryLevelStep
    import BinaryInvolutions
    module Six = BinaryInvolutions.Along {A₆} c₆ using (Exponent; Involutions)
    module Seven = BinaryInvolutions.Along {A₇} c₇ using (Exponent; Involutions)
    module Step = BinaryLevelStep.At c₆ c₇ E₆ (trivGroupHom {H = A₇}) (λ _ → refl) 2
      using (back; involutions)

    module At (h : Cup.James) (p : Cup.Agreement R.encode R.u h) where
      open On h p
      module B = BinaryKernelBound.At c₆ E₆ using (BoundAt; compare)

      abstract
        small : B.BoundAt 2
        small = B.compare J₆.i (J₆.Count.monic finite) 2 edge cover (source-bound edge (fin-bound 2))

    abstract
      small : BinaryKernelBound.At.BoundAt c₆ E₆ 2
      small r = T.rec (StemThree.FiniteFamilyBound.isPropBound _ _)
        (λ { (h , p) → At.small h p r }) (Cup.extension R.encode R.one R.u R.letter)

      bits : Size 16 A₇ → Six.Involutions 8 → Seven.Involutions 4
      bits t = Step.involutions 4 1 (BinaryLevelStep.unit A₇) 16 t (small 1)

      back : Size 32 A₆ → Size 16 A₇ → Six.Exponent → Seven.Exponent → Large A₇ → Large A₆
      back g n = Step.back 16 1 (BinaryLevelStep.unit A₇) n (small 3) g

  private module EighteenSixInvolutions where
    -- The correction detected by H₆ lifts through right composition
    -- by η, and so is represented by an involution.
    open import Cubical.Foundations.Equiv using (invEq; retEq)
    open import Cubical.Data.Nat using (zero; suc)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.Data.Fin.Base using (Fin; fzero)
    open import Cubical.HITs.Sn.Base using (S₊∙)
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.Algebra.Group.Morphisms
    open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom; GroupEquiv→GroupHom)
    open import ChosenCharts using (C; _⊕_)
    open import PeriodCharts using (period)
    open import ThreeByThree using (send; Period)
    open import FiniteKernelLift using (Family)
    open import KernelLabels using (Reach)
    open import ThirteenUpperCharts using (twenty-four-eleven; module OnEleven)
    open import SixHopfParity using (module L)
    open import LowProducts using (η)
    open import MuProduct using (module Right)
    open import SeventeenSixExponent using (module Twelve)
    open import EighteenSixExact using (A₅; A₆; c₅; c₆; Y; E₅; H; module On; finite)
    open import BinaryBounds using (Upper; Image; module Along)
    import SixteenFifthMono as Prev
    import SixJames
    import BinaryReach
    open IsGroupHom

    open import Cubical.Algebra.Group.ZAction using (rUnitℤ·)
    open import Cubical.Data.Int.Base using (pos)
    open import BinaryLevelStep using (Labels)
    open import BinarySaturation using (Size)
    open import BinaryInvolutions using (Large)
    open import EighteenFifthImage using (family)
    open import FourteenSevenEleven using (marked-eleven)
    open import TenBinaryChart using (module Q; σ²₁₁)
    open import EighteenFifthExact using (Z)
    import BinaryLevelStep
    import BinaryInvolutions
    import EighteenSixLower as V

    module Five = BinaryInvolutions.Along {A₅} c₅ using (Exponent; Involutions)
    module Six = BinaryInvolutions.Along {A₆} c₆ using (Exponent; Involutions)

    module At (h : SixJames.James) (p : SixJames.Agreement h) where
      private
        module A = GroupStr (snd A₆) using (1g)
        from : (v : fst A₆) → Period 2 A₆ v → fst (H h) v ≡ fst family (1 , tt) → Labels (H h) 2
        from v t e = a , order , λ i j q → snd family (sym (value i) ∙ q ∙ value j)
          where
          a : Fin 2 → fst A₆
          a (0 , tt) = A.1g
          a (1 , tt) = v
          order : (i : Fin 2) → Period 2 A₆ (a i)
          order (0 , tt) = rUnitℤ· A₆ (pos 2)
          order (1 , tt) = t
          value : (i : Fin 2) → fst (H h) (a i) ≡ fst family i
          value (0 , tt) = pres1 (snd (H h)) ∙ sym (pres1 (snd twenty-four-eleven))
          value (1 , tt) = e

      abstract
        section : T.∥ Labels (H h) 2 ∥₁
        section = T.map (λ { (v , t) → from (fst (Right.by-η (S₊∙ 6) 20) v)
          (Right.twice (S₊∙ 6) 20 v) (L.Right.natural 22 21 (η 19) h v
            ∙ cong (fst (Right.by-η (S₊∙ 11) 20)) t ∙ sym OnEleven.correction) })
          (Prev.At.surjective h p Twelve.generator)

      module Step = BinaryLevelStep.At c₅ c₆ E₅ (H h) (On.annihilate h p) 2 using (back; involutions)
      module With (m : Q.Mark Z σ²₁₁) where
        module K = V.At h p m using (small)
        abstract
          bits : Size 32 A₆ → Five.Involutions 8 → Six.Involutions 8
          bits n x = T.rec T.squash₁ (λ s → Step.involutions 4 2 s 32 n (K.small 1) x) section

          back : Size 32 A₅ → Size 32 A₆ → Five.Exponent → Six.Exponent → Large A₆ → Large A₅
          back g n p q x = T.rec T.squash₁ (λ s → Step.back 16 2 s n (K.small 3) g p q x) section

    abstract
      bits : Size 32 A₆ → Five.Involutions 8 → Six.Involutions 8
      bits n x = T.rec2 T.squash₁ (λ { (h , p) m → At.With.bits h p m n x })
        SixJames.extension marked-eleven

      back : Size 32 A₅ → Size 32 A₆ → Five.Exponent → Six.Exponent → Large A₆ → Large A₅
      back g n p q x = T.rec2 T.squash₁ (λ { (h , t) m → At.With.back h t m g n p q x })
        SixJames.extension marked-eleven

  open import BinarySaturation using (Size)
  open import BinaryInvolutions using (Large; height)
  open import EighteenSixExact using (A₅; A₆; c₅; c₆)
  open import EighteenEightBound using (A₇; c₇)
  open EighteenSixInvolutions using (module Five; module Six)
  open EighteenSevenInvolutions using (module Seven)

  module S = EighteenSixInvolutions using (back; bits)
  module V = EighteenSevenInvolutions using (back; bits)

  module With (a : Size 32 A₅) (b : Size 32 A₆) (c : Size 16 A₇) where
    abstract
      five-bits : Five.Involutions 8
      five-bits = EighteenFifthBits.bits a

      six-bits : Six.Involutions 8
      six-bits = S.bits b five-bits

      seven-bits : Seven.Involutions 4
      seven-bits = V.bits c six-bits

      five : Five.Exponent
      five = height {A₅} c₅ 4 8 (3 , refl) a five-bits

      six : Six.Exponent
      six = height {A₆} c₆ 4 8 (3 , refl) b six-bits

      exponent : Seven.Exponent
      exponent = height {A₇} c₇ 2 4 (1 , refl) c seven-bits

      to-six : Large A₇ → Large A₆
      to-six = V.back b c six exponent

      to-five : Large A₇ → Large A₅
      to-five x = S.back a b five six (to-six x)

import EighteenOrders as Count
module Height = EighteenSevenHeight using (module With)

open Height.With Count.five Count.six Count.seven public
