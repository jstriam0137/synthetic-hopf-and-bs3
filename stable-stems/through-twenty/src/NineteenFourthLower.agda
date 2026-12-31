{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineteenFourthLower where

-- E₄ loses at most the sixteen classes from π₂₅ S⁹, while H₅
-- has a nonzero binary value. This gives 128 / 16 · 2 = 16.

private module NineteenFourthHopf where
  -- The previous quaternionic group has dyadic exponent eight.
  -- Its James boundary thus kills the eighth multiple of the
  -- long class on S⁹, giving a nontrivial H₅ value.

  open import Cubical.Foundations.Prelude
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Data.Nat using (zero; suc)
  open import Cubical.Data.Int.Base using (pos)

  private module NineteenFourthAxis where
    -- The two points at distance eight along the C₁₆ factor.
    open import Cubical.Data.Fin.Base using (Fin; fzero; fone)
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
    open import FiniteKernelLift using (Family)
    open import ThreeByThree using (Period)
    open import FifteenBinaryAxes using (Y; Three)

    unit : fst Y
    unit = fone , GroupStr.1g (snd Three)

    mark : Fin 2 → fst Y
    mark (zero , tt) = GroupStr.1g (snd Y)
    mark (suc zero , tt) = pos 8 ℤ[ Y ]· unit

    private
      tag : Fin 16 → Fin 2
      tag (zero , _) = fzero
      tag (suc _ , _) = fone

      abstract
        reads : (i : Fin 2) → tag (fst (mark i)) ≡ i
        reads (zero , tt) = refl
        reads (suc zero , tt) = refl

    axis : Family 2 (fst Y)
    fst axis = mark
    snd axis {i} {j} h = sym (reads i) ∙ cong (λ z → tag (fst z)) h ∙ reads j

    abstract
      two : (i : Fin 2) → Period 2 Y (mark i)
      two (zero , tt) = refl
      two (suc zero , tt) = refl

  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Fin.Base using (Fin)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as S
  open import Cubical.Homotopy.Connected using (isConnectedSubtr)
  open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import ChosenCharts using (C)
  open import ThreeByThree using (send; Period)
  open import FiveFibre using (James; Agreement)
  open import OddSphereFiniteness using (module Odd)
  open import FifteenNineDescent using (B₉)
  open import FifteenBinaryAxes using (Y; sixteen; module At)
  open import FifteenComplete using (twenty-four-nine)
  open import EighteenFourthBinaryImage using () renaming (c₄ to c)
  open import EighteenFourthExponent using (finite; reduced)
  open NineteenFourthAxis using (axis; mark; unit; two)
  open import FiniteKernelLift using (Family)
  open import KernelLabels using (Reach)
  open import LoopHopf using (module Between)
  import BinaryReach
  import FifthJamesDegree
  import LoopCancellation
  open IsGroupHom

  module L = Between (S₊∙ 4) (S₊∙ 8) using (module Source; module Target; H)
  module N = At (C 16) twenty-four-nine using (binary; mono)
  family : Family 2 (fst B₉)
  fst family i = fst N.binary (mark i)
  snd family {i} {j} q = snd axis {i} {j} (N.mono {mark i} {mark j} q)

  module On (h : James) (p : Agreement h) where
    module J = FifthJamesDegree.On h p using (module F; module G; module I₀; module Range; high)

    module V = L.Target 22 using (adj; down; up)
    module M = L.Source 22 using (adj; up)
    H = L.H h 22
    private
      module C₀ = LoopCancellation.For J.G.fib (isConnectedSubtr 4 3 J.I₀.connected) 19 J.high
        using (cancel)
      W = π'Gr 20 J.G.fib
      d = compGroupHom N.binary J.Range.d
      abstract
        cancel : (x : fst W) → Period 16 W x → x ≡ 1π' 21
        cancel x t = C₀.cancel x (C₀.cancel (pos 2 ℤ[ W ]· x)
          (sym (multiply W x 2 2) ∙ C₀.cancel (pos 4 ℤ[ W ]· x)
            (sym (multiply W x 2 4) ∙ C₀.cancel (pos 8 ℤ[ W ]· x) (sym (multiply W x 2 8) ∙ t))))

        eight : (x : fst Y) → isInKer d (pos 8 ℤ[ Y ]· x)
        eight x = homPresℤ· d x (pos 8) ∙ T.rec (S.squash₂ _ _) (λ { (v , t , r , u) →
          subst (Period 8 (π'Gr 21 J.F.fib)) t (send {n = 8} J.Range.i v (reduced r v u)) })
          (BinaryReach.lift c J.Range.i 4 _ (send {n = 16} d x (sixteen x))
            (J.G.Ker-B→fib⊂Im-A→B 20 _ (cancel _ (send {n = 16}
              (compGroupHom d (J.G.B→fib 20)) x (sixteen x)))) finite)

        killed : (i : Fin 2) → isInKer d (mark i)
        killed (zero , tt) = pres1 (snd d)
        killed (suc zero , tt) = eight unit

    abstract
      hit : (i : Fin 2) → isInIm H (fst family i)
      hit i = T.map (λ { (v , e) → fst M.up v ,
        cong (fst V.up) (cong (fst (J.F.A→B 22)) (Iso.ret (fst M.adj) v) ∙ e)
          ∙ Iso.sec (fst V.adj) (fst family i) })
        (J.F.Ker-B→fib⊂Im-A→B 21 (fst V.down (fst family i)) (killed i))

      reach : (i : Fin 2) → Reach H (fst family i)
      reach i = BinaryReach.lift (Cubical.Homotopy.Group.Base.π'-comm 22 {A = S₊∙ 5})
        H 1 _ (send {n = 2} N.binary (mark i) (two i)) (hit i) (Odd.bounded 1 18)

private module NineteenFourthRange where
  -- In degree twenty-five both sides of the comparison vanish.
  -- This is the last column needed for E₄ on the nineteenth diagonal.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Equiv using (isEquiv)
  open import Cubical.Foundations.Pointed
  open import Cubical.Functions.Embedding using (isEmbedding; isEquiv→isEmbedding)
  open import Cubical.Data.Nat using (ℕ; suc; _^_; _+_)
  open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
  import Cubical.HITs.SetTruncation as S
  open import Cubical.Homotopy.Connected using (isConnectedSubtr; isConnectedPath)
  open import LoopDetection using (Mod)
  open import FibreCohomology using (fibre; down)
  open import FiveFibre using (James; Agreement)
  import FiveFibreCore
  open import Cubical.Homotopy.Group.LES using (module π'LES)
  import FiveRestriction as R
  import FiveColumns
  import JamesSixteen
  import JamesTwentiethColumn
  open import Cubical.Algebra.AbGroup.Base using (AbGroup)
  open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
  open import FiveRestriction using (U; V; module Extend)
  import FiveVanishNine as Nine
  import FifthJamesDegree as Old
  import OddJames as O
  import SuspensionColumns as Columns

  module Through (h : U → V) (A : AbGroup ℓ-zero) where
    private
      module C = Columns.For.On (S₊∙ 4) V
        (isConnectedSubtr 3 6 (isConnectedPath 9 (sphereConnected 9) _ _)) h A
        using (column; embedding; vanishing)
      module N = Nine.On A using (H; away)
      module O₄ = O.On A using (five; sphere)

      off : (n : ℕ) → isContr (N.H (4 + n)) → isContr (N.H n)
        → isContr S.∥ (U → EM A (4 + n)) ∥₂ → isEquiv (C.column (4 + n))
      off n p q = C.vanishing (4 + n) p (subst (λ Z → isContr S.∥ (V → Z) ∥₂)
        (sym (O₄.sphere 4 n)) q)

    abstract
      test : isEquiv (C.column 8) → isEquiv (C.column 12) → isEquiv (C.column 16)
        → isEquiv (C.column 20) → isEquiv (C.column 24) → isEmbedding (Extend.compare A 25 h)
      test a b c d e = C.embedding 25 ((Old.Through.through h A a b c d , e) ,
        off 21 (N.away 3 0 6 refl) (N.away 2 4 2 refl) (O₄.five 12))

  import JamesSixthColumn
  import BinaryJamesRange

  module On (h : James) (p : Agreement h) where
    module F = π'LES h using (fib)
    module I₀ = FiveFibre.On h p using (connected; j)
    module G = π'LES I₀.j

    abstract
      high : Mod 2 G.fib 23
      high Z two = fibre (fst I₀.j) (isConnectedSubtr 3 2 (FiveFibreCore.Outer.connected h)) Z 23
        (isEquiv→isEmbedding (R.restriction (fst h) refl (fst I₀.j) (λ _ → refl) Z 24
          (Through.test (fst h) Z (FiveColumns.On.eight h p Z two)
            (FiveColumns.On.twelve h p Z two) (JamesSixteen.On.sixteen h p Z two)
            (JamesTwentiethColumn.On.twenty h p Z two)
            (JamesSixthColumn.On.twenty-four h p Z two)))) (pt F.fib)

    module Range = BinaryJamesRange.At (S₊∙ 4) (S₊∙ 8) h I₀.j (λ _ → refl) 20
      (isConnectedSubtr 4 3 I₀.connected) high

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Data.FinSet.Properties using (isFinSet→Discrete)
import Cubical.HITs.PropositionalTruncation as T
open import StemThree.FiniteFamilyBound using (source-bound)
open import StemThree.BoundTransfers using (fin-bound; equivalence-bound)
open import OddSphereFiniteness using (module Odd)
open import FiveFibre using (James; Agreement)
open import FiveJames using (extension)
open import SixteenMiddle using (sixteen-elements)
open import BinaryAscent using (Lower; advance)
open import NineteenFourthBottom public using (A₄; A₅; c₄; c₅; E₄; four; finite)
open NineteenFourthHopf using (family)

import BinaryKernelBound

module Kernel = BinaryKernelBound.At c₄ E₄ using (BoundAt; compare)
module On (h : James) (a : Agreement h) where
  module J = NineteenFourthRange.On.Range h a
  module V = NineteenFourthHopf.On h a

  abstract
    bound : Kernel.BoundAt 16
    bound = Kernel.compare J.i (J.Count.monic finite) 16 (fst J.d)
      (λ _ x _ → J.previous x) (source-bound (fst J.d)
        (equivalence-bound sixteen-elements (fin-bound 16)))

    lower : Lower {A₅} 16 c₅
    lower = advance c₄ c₅ E₄ V.H J.U.annihilate 16 8 2 bound
      (isFinSet→Discrete (Odd.finite 1 18)) four family V.reach

abstract
  five : Lower {A₅} 16 c₅
  five = T.rec T.squash₁ (λ { (h , p) → On.lower h p }) extension
