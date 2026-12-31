{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenFourthKernel where

open import Cubical.Data.Unit using (tt)
-- Remove the odd coordinates of the incoming group and read the
-- residual boundary in the subgroup killed by eight. This reduces
-- the C₁₆ coordinate to C₈ without requiring the full integral EHP.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _^_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Foundations.Equiv using (invEq; secEq; invEquiv)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; 1π')
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemThree.FiniteFamilyBound using (source-bound; isPropBound; Bound)
open import StemThree.BoundTransfers using (fin-bound; equivalence-bound)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ChosenCharts using (C)
open import ThreeByThree using (send; Period)
open import FiveFibre using (James; Agreement)
open import OddSphereFiniteness using (module Odd)
open import FifteenThroughSeven using (G₉)
open import FifteenNineDescent using (B₉)
open import FifteenBinaryAxes using (Z; Y; all; sixteen; module At)
open import EighteenFourthBinaryImage using (A₄; E₄; c₄)
open import EighteenFourthExponent using (finite; reduced)
open import KernelLabels using (restricted)
open import BinaryBounds using (Upper; module Along)
open import EighteenSixExact using (A₅; c₅)
open import EighteenThirdKernel using (G; c)
open import FifteenMiddle using (twenty-four-nine)
open import Cubical.Data.FinSet.Properties using (isFinSet→Discrete)
import EighteenFourthBinaryImage as Hopf
import EighteenFourthExponent as Four
import FiveJames
import BinaryAscent
import BinaryReach
import BinaryKernelBound
import BinaryJamesRange
import FifthJamesDegree
import LoopCancellation
import ProjectedBoundary
open IsGroupHom

module Bit = Torsion A₄ c₄ 8
module Kernel = BinaryKernelBound.At c₄ E₄ using (BoundAt; bound)

module On (h : James) (p : Agreement h) (e : GroupEquiv G₉ B₉) where
  module J = FifthJamesDegree.On h p using (module G; module I₀; module Range; high)

  module N = At (C 16) e using (binary; cover)
  private
    module C₀ = LoopCancellation.For J.G.fib (isConnectedSubtr 4 3 J.I₀.connected) 19
      J.high using (cancel)
    W = π'Gr 20 J.G.fib
    i = restricted c₄ J.Range.i 3
    d = compGroupHom N.binary J.Range.d
    forget : GroupHom Bit.group A₄
    forget = fst , makeIsGroupHom (λ _ _ → refl)
    abstract
      cancel : (x : fst W) → Period 16 W x → x ≡ 1π' 21
      cancel x t = C₀.cancel x (C₀.cancel (pos 2 ℤ[ W ]· x)
        (sym (multiply W x 2 2) ∙ C₀.cancel (pos 4 ℤ[ W ]· x)
          (sym (multiply W x 2 4) ∙ C₀.cancel (pos 8 ℤ[ W ]· x) (sym (multiply W x 2 8) ∙ t))))

      lifts : (x : fst Y) → isInIm i (fst d x)
      lifts x = T.map (λ { (v , t , r , u) → (v , reduced r v u) , t })
        (BinaryReach.lift c₄ J.Range.i 4 _ (send {n = 16} d x (sixteen x))
          (J.G.Ker-B→fib⊂Im-A→B 20 _ (cancel _ (send {n = 16}
            (compGroupHom d (J.G.B→fib 20)) x (sixteen x)))) finite)

    module B = ProjectedBoundary.Along d i forget lifts
      (λ x y t → cong fst (J.Range.Count.monic finite 3 {x} {y} t)) using (boundary; computes; cover)
    module S₀ = ProjectedBoundary.Shorten 15 6 c₄ B.boundary using (module At)

    abstract
      order : (x : fst Y) → Period 8 A₄ (fst B.boundary x)
      order x = T.rec (S.squash₂ _ _) (λ { (v , t) →
        subst (Period 8 A₄) (sym (B.computes x v t)) (snd v) }) (lifts x)

    module R = S₀.At (order ((1 , tt) , ((0 , tt) , (0 , tt)) , (0 , tt))) using (cover; reduced)

  edge : GroupHom Z A₄
  edge = R.reduced

  abstract
    cover : (r : ℕ) (x : fst A₄) → Period (2 ^ r) A₄ x → isInKer E₄ x → isInIm edge x
    cover r x t z = R.cover x (B.cover (x , reduced r x t) (T.map (λ { (v , p , b , q) →
      let u , a = N.cover b v q in u , cong (fst J.Range.d) a ∙ p })
      (BinaryReach.lift (π'-comm 22 {A = S₊∙ 9}) J.Range.d r _ (send {n = 2 ^ r} J.Range.i x t)
        (J.Range.previous x z) (Odd.bounded 3 14))))

    small : Bound 64 (fst Z)
    small = equivalence-bound all (fin-bound 64)

    bound : Kernel.BoundAt 64
    bound = Kernel.bound 64 (fst edge) cover (source-bound (fst edge) small)

    upper : Upper {A₅} 32 c₅ → Upper {A₄} 1024 c₄
    upper t = Along.extend c₄ c₅ E₄ 16 64 (fst edge) (Hopf.On.image h p t)
      cover (source-bound (fst edge) small)

    ascent : BinaryAscent.Lower {A₄} 1024 c₄ → BinaryAscent.Lower {A₅} 32 c₅
    ascent a = BinaryAscent.advance c₄ c₅ E₄ (Hopf.H h) (Hopf.On.X.annihilate h p)
      64 16 2 bound (isFinSet→Discrete (Odd.finite 1 17)) a Hopf.family (Hopf.On.reach h p)

abstract
  upper : Upper {A₅} 32 c₅ → Upper {A₄} 1024 c₄
  upper t r = T.rec2 (isPropBound _ _) (λ { (h , p) e → On.upper h p e t r })
    FiveJames.extension twenty-four-nine

  three : Upper {A₅} 32 c₅ → Upper {G} 16 c
  three t = Four.cancel (upper t)

  ascent : BinaryAscent.Lower {A₄} 1024 c₄ → BinaryAscent.Lower {A₅} 32 c₅
  ascent a = T.rec2 T.squash₁ (λ { (h , p) e → On.ascent h p e a })
    FiveJames.extension twenty-four-nine
